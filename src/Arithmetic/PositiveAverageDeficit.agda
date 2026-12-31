{-# OPTIONS --safe --without-K #-}
-- Summed deficits of the positive-part average.
--
-- Arithmetic.PositiveAverage.Forward builds a run of T forward steps from a
-- state x, and each step records its block deficits u (the Response.u values of
-- the composition used at that step). This module sums them along the run.
-- Write c = d + η. The bound proved here is, for the run from x = 0
-- with terminal state f and cumulative deficit D = Σ_t u_t (coordinatewise):
--
--   Tri (T·c) D x f :  D_i + x_i ≤ f_i + T·c  for every coordinate i.
--
-- Each step satisfies u_i ≤ y_i + c (PositiveAverage.Shift), where
-- y_i = clip(raw_i) − d. The advanced state
-- x′ = pos(x + y) satisfies x + y ≤ x′ (Lift). Induction on the plan gives Tri.
--
-- Final bound (deficit-bound): if T·m·(B+d)² ≤ (Tℓ)², then
--
--   Σ_t u_{t,i} ≤ T(d + η + ℓ)     for every coordinate i.
--
-- The proof uses Forward.run-bound for Σ f_i² ≤ T m (B+d)², and the
-- square comparison f_i ≤ Tℓ for nonnegative f_i.

module Arithmetic.PositiveAverageDeficit where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; zipWith; length; replicate)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.Nat.Base using (ℕ; zero; suc; pred)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)

open import Arithmetic.NatRational using (natℚ; nat-zero; nat-suc; nat-nonneg)
open import Arithmetic.PositiveAdvance using (Steps; old; pos-nonneg)
open import Arithmetic.PositivePartSquare using (pos; pos-yes)
open import Arithmetic.PositiveRun using (Run; value)
open import Arithmetic.PositiveAverage using
  (Response; sqP; mul-nonneg; sumℚ-nonneg; module Forward)
open import Arithmetic.PositiveAverage public using
  (Shift; snil; scons; ring-r1; ring-r2; ring-c; add-mono; rearr)

------------------------------------------------------------------------
-- Pointwise relations on three lists. Each constructor fixes the
-- lengths, so length mismatches are impossible by typing.

-- x_i + y_i ≤ p_i for every coordinate.
data Lift : List ℚ → List ℚ → List ℚ → Set where
  lnil  : Lift [] [] []
  lcons : ∀ {x y p xs ys ps} → x + y ≤ p → Lift xs ys ps → Lift (x ∷ xs) (y ∷ ys) (p ∷ ps)

-- δ_i + a_i ≤ φ_i + t for every coordinate: D, start x, final f.
data Tri (t : ℚ) : List ℚ → List ℚ → List ℚ → Set where
  tnil  : Tri t [] [] []
  tcons : ∀ {δ a φ D x f} → δ + a ≤ φ + t → Tri t D x f → Tri t (δ ∷ D) (a ∷ x) (φ ∷ f)

------------------------------------------------------------------------
-- Ring and order helpers

ring-a : ∀ y c δ x → ((y + c) + δ) + x ≡ c + (δ + (x + y))
ring-a = solve-∀

ring-b : ∀ c φ t → c + (φ + t) ≡ φ + (t + c)
ring-b = solve-∀

ring-suc : ∀ a c → (a + 1ℚ) * c ≡ a * c + c
ring-suc = solve-∀

ring-t : ∀ a l c → a * l + a * c ≡ a * (c + l)
ring-t = solve-∀

-- x ≤ pos x.
z≤pos : ∀ z → z ≤ pos z
z≤pos z with QP.≤-total 0ℚ z
... | inj₁ h = QP.≤-reflexive (sym (pos-yes h))
... | inj₂ z≤0 = QP.≤-trans z≤0 (pos-nonneg z)

-- If u ≤ y + c, x + y ≤ p and δ + p ≤ φ + t, then (u + δ) + x ≤ φ + (t + c).
step-ineq : ∀ {u y x p δ φ t c} → u ≤ y + c → x + y ≤ p → δ + p ≤ φ + t →
            (u + δ) + x ≤ φ + (t + c)
step-ineq {u} {y} {x} {p} {δ} {φ} {t} {c} hu hxy hD =
  QP.≤-trans s1 (QP.≤-trans (QP.≤-reflexive e1) (QP.≤-trans s3 (QP.≤-trans s4 (QP.≤-reflexive e2))))
  where
  s1 : (u + δ) + x ≤ ((y + c) + δ) + x
  s1 = add-mono (u + δ) ((y + c) + δ) x x (add-mono u (y + c) δ δ hu QP.≤-refl) QP.≤-refl
  e1 : ((y + c) + δ) + x ≡ c + (δ + (x + y))
  e1 = ring-a y c δ x
  s3 : c + (δ + (x + y)) ≤ c + (δ + p)
  s3 = add-mono c c (δ + (x + y)) (δ + p) QP.≤-refl (add-mono δ δ (x + y) p QP.≤-refl hxy)
  s4 : c + (δ + p) ≤ c + (φ + t)
  s4 = add-mono c c (δ + p) (φ + t) QP.≤-refl hD
  e2 : c + (φ + t) ≡ φ + (t + c)
  e2 = ring-b c φ t

-- tcons with explicit arguments, for unification.
tcons' : ∀ (t δ a φ : ℚ) {D x f} → δ + a ≤ φ + t → Tri t D x f → Tri t (δ ∷ D) (a ∷ x) (φ ∷ f)
tcons' _ _ _ _ h ht = tcons h ht

-- One step: the deficits of the step and the advanced state give the bound
-- for the total deficit.
step-tri : ∀ {t c xs ys us Ds x' fs} → Shift c us ys → Lift xs ys x' → Tri t Ds x' fs →
           Tri (t + c) (zipWith _+_ us Ds) xs fs
step-tri snil lnil tnil = tnil
step-tri {t} {c} (scons {u = u} hu hs) (lcons {x = x} {p = p} hxy hl) (tcons {δ = δ} {a = a} {φ = φ} hD ht) =
  tcons' (t + c) (u + δ) x φ (step-ineq {u = u} {x = x} {p = p} {δ = δ} {φ = φ} {t = t} {c = c} hu hxy hD)
         (step-tri hs hl ht)

-- The advanced state dominates x + y.
pos-lift : ∀ xs ys → length ys ≡ length xs →
           Lift xs ys (map (λ p → pos (proj₁ p + proj₂ p)) (zipWith _,_ xs ys))
pos-lift [] [] _ = lnil
pos-lift (x ∷ xs) (y ∷ ys) h = lcons (z≤pos (x + y)) (pos-lift xs ys (cong pred h))
pos-lift [] (_ ∷ _) ()
pos-lift (_ ∷ _) [] ()

-- Zero start: Tri 0 with zero deficits.
zero-le : ∀ x → 0ℚ + x ≤ x + 0ℚ
zero-le x = QP.≤-reflexive (trans (QP.+-identityˡ x) (sym (QP.+-identityʳ x)))

tri-zero : ∀ xs → Tri 0ℚ (replicate (length xs) 0ℚ) xs xs
tri-zero [] = tnil
tri-zero (x ∷ xs) = tcons (zero-le x) (tri-zero xs)

-- Bound of each coordinate of D from Tri, when all x_i ≥ 0 and f_i ≤ b.
tri-bound : ∀ {t b D x f} → Tri t D x f → All (0ℚ ≤_) x → All (λ φ → φ ≤ b) f →
            All (λ δ → δ ≤ b + t) D
tri-bound tnil _ _ = []ₐ
tri-bound {t} {b} (tcons {δ} {a} {φ} h ht) (ha ∷ₐ hx) (hφ ∷ₐ hf) =
  QP.≤-trans (QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ δ))) (add-mono δ δ 0ℚ a QP.≤-refl ha))
             (QP.≤-trans h (add-mono φ b t t hφ QP.≤-refl))
  ∷ₐ tri-bound ht hx hf

-- Retarget a bound along an equality of bounds.
retarget : ∀ {X Y xs} → X ≡ Y → All (λ δ → δ ≤ X) xs → All (λ δ → δ ≤ Y) xs
retarget _ []ₐ = []ₐ
retarget eq (h ∷ₐ hs) = QP.≤-trans h (QP.≤-reflexive eq) ∷ₐ retarget eq hs

------------------------------------------------------------------------
-- Square comparison: a ≤ b from a² ≤ b² for nonnegative a, b.

sq-le : ∀ a b → 0ℚ ≤ a → 0ℚ ≤ b → a * a ≤ b * b → a ≤ b
sq-le a b ha hb sq with a QP.≤? b
... | yes a≤b = a≤b
... | no ¬a≤b = ⊥-elim (QP.<-irrefl refl (QP.<-≤-trans s1 s3))
  where
  b<a : b < a
  b<a = QP.≰⇒> ¬a≤b
  0<a : 0ℚ < a
  0<a = QP.≤-<-trans hb b<a
  s1 : b * a < a * a
  s1 = QP.*-monoˡ-<-pos a {{positive 0<a}} b<a
  s2 : b * b ≤ a * b
  s2 = QP.*-monoʳ-≤-nonNeg b {{nonNegative hb}} (QP.<⇒≤ b<a)
  s3 : a * a ≤ b * a
  s3 = QP.≤-trans sq (QP.≤-trans s2 (QP.≤-reflexive (QP.*-comm a b)))

-- Squares of pos entries are nonnegative, and so is their sum.
sq-all : ∀ f → All (0ℚ ≤_) (map (λ z → pos z * pos z) f)
sq-all [] = []ₐ
sq-all (z ∷ f) = mul-nonneg (pos z) (pos z) (pos-nonneg z) (pos-nonneg z) ∷ₐ sq-all f

sq-sum-nonneg : ∀ f → 0ℚ ≤ sqP f
sq-sum-nonneg f = sumℚ-nonneg (sq-all f)

grow-le : ∀ a b → 0ℚ ≤ a → b ≤ a + b
grow-le a b ha = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ b))) (add-mono 0ℚ a b b ha QP.≤-refl)

grow-head : ∀ a b → 0ℚ ≤ b → a ≤ a + b
grow-head a b hb = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ a))) (add-mono a a 0ℚ b QP.≤-refl hb)

-- Every nonnegative entry φ of f satisfies φ ≤ b when sqP f ≤ b².
coord-le : ∀ f b → 0ℚ ≤ b → All (0ℚ ≤_) f → sqP f ≤ b * b → All (λ φ → φ ≤ b) f
coord-le [] _ _ []ₐ _ = []ₐ
coord-le (φ ∷ f) b hb (hφ ∷ₐ hf) le =
  subst (λ z → z ≤ b) (pos-yes hφ) (sq-le (pos φ) b (pos-nonneg φ) hb headSq)
  ∷ₐ coord-le f b hb hf tailLe
  where
  sqφ≥0 : 0ℚ ≤ pos φ * pos φ
  sqφ≥0 = mul-nonneg (pos φ) (pos φ) (pos-nonneg φ) (pos-nonneg φ)
  headSq : pos φ * pos φ ≤ b * b
  headSq = QP.≤-trans (grow-head (pos φ * pos φ) (sqP f) (sq-sum-nonneg f)) le
  tailLe : sqP f ≤ b * b
  tailLe = QP.≤-trans (grow-le (pos φ * pos φ) (sqP f) sqφ≥0) le

------------------------------------------------------------------------
-- The forward plan with deficits

module Deficit (m₀ K : ℕ) (Kpos : 0ℚ < natℚ K) (B c η d : ℚ)
               (0≤B : 0ℚ ≤ B) (0≤η : 0ℚ ≤ η) (0≤d : 0ℚ ≤ d)
               (hd : natℚ K * d ≡ c + B * natℚ (suc m₀) + natℚ K * η)
               (resp : Response (suc m₀) K B c η) where

  private module F = Forward m₀ K Kpos B c η d 0≤B 0≤η 0≤d hd resp
  open F public using
    ( c0; Valid; shift-of; shifted-shift; Choice; spike; spike-sum; spike-len
    ; zeroChoice; posChoice; choose; Bd≥0; zeros-valid )

  -- Cumulative level of T steps.
  tlevel : ℕ → ℚ
  tlevel zero = 0ℚ
  tlevel (suc T) = tlevel T + c0

  tlevel-eq : ∀ T → tlevel T ≡ natℚ T * c0
  tlevel-eq zero = sym (trans (cong (_* c0) nat-zero) (QP.*-zeroˡ c0))
  tlevel-eq (suc T) =
    trans (cong (_+ c0) (tlevel-eq T)) (sym (trans (cong (_* c0) (nat-suc T)) (ring-suc (natℚ T) c0)))

  -- Forward plan of T steps from x, with the cumulative deficits dsum.
  record Plan (T : ℕ) (x : List ℚ) : Set where
    field
      steps       : Steps
      run         : Run (B + d) steps T
      first       : map proj₁ (old steps) ≡ x
      final       : List ℚ
      final-valid : Valid final
      value-sq    : value run ≡ sqP final
      dsum        : List ℚ
      dsum-good   : Tri (tlevel T) dsum x final

  -- The cumulative deficits of a step by ch followed by T steps, and of T steps.
  mutual
    dsum : (T : ℕ) (x : List ℚ) → Valid x → List ℚ
    dsum zero x _ = replicate (length x) 0ℚ
    dsum (suc T) x vx = dsumStep T x vx (choose x vx)

    dsumStep : (T : ℕ) (x : List ℚ) → Valid x → Choice x → List ℚ
    dsumStep T x vx ch = zipWith _+_ (Choice.du ch) (dsum T (F.next x ch) (F.next-valid x vx ch))

  mutual
    dsum-tri : (T : ℕ) (x : List ℚ) (vx : Valid x) →
               Tri (tlevel T) (dsum T x vx) x (F.Plan.final (F.plan T x vx))
    dsum-tri zero x _ = tri-zero x
    dsum-tri (suc T) x vx = dsumStep-tri T x vx (choose x vx)

    dsumStep-tri : (T : ℕ) (x : List ℚ) (vx : Valid x) (ch : Choice x) →
                   Tri (tlevel (suc T)) (dsumStep T x vx ch) x (F.Plan.final (F.planStep T x vx ch))
    dsumStep-tri T x vx ch =
      step-tri shift (pos-lift x y (trans y-len (sym (proj₂ vx))))
               (dsum-tri T (F.next x ch) (F.next-valid x vx ch))
      where open Choice ch

  private
    with-deficits : ∀ {T x} (P : F.Plan T x) (D : List ℚ) → Tri (tlevel T) D x (F.Plan.final P) → Plan T x
    with-deficits P D h = record
      { steps = F.Plan.steps P
      ; run = F.Plan.run P
      ; first = F.Plan.first P
      ; final = F.Plan.final P
      ; final-valid = F.Plan.final-valid P
      ; value-sq = F.Plan.value-sq P
      ; dsum = D
      ; dsum-good = h
      }

  plan : (T : ℕ) (x : List ℚ) → Valid x → Plan T x
  plan T x vx = with-deficits (F.plan T x vx) (dsum T x vx) (dsum-tri T x vx)

  planStep : (T : ℕ) (x : List ℚ) → Valid x → Choice x → Plan (suc T) x
  planStep T x vx ch = with-deficits (F.planStep T x vx ch) (dsumStep T x vx ch) (dsumStep-tri T x vx ch)

  zeros : List ℚ
  zeros = replicate (suc m₀) 0ℚ

  -- The plan from zero: Σ_i f_i² ≤ T m (B+d)² and the cumulative deficits D with
  -- D_i ≤ f_i + T c0, where f is the terminal state.
  value-le : (T : ℕ) → sqP (Plan.final (plan T zeros zeros-valid))
               ≤ natℚ (T ℕ.* suc m₀) * ((B + d) * (B + d))
  value-le = F.run-bound

  deficit-bound : (T : ℕ) (ℓ : ℚ) → 0ℚ ≤ ℓ →
                  natℚ (T ℕ.* suc m₀) * ((B + d) * (B + d)) ≤ (natℚ T * ℓ) * (natℚ T * ℓ) →
                  All (λ δ → δ ≤ natℚ T * (c0 + ℓ)) (Plan.dsum (plan T zeros zeros-valid))
  deficit-bound T ℓ hℓ H = retarget eq (tri-bound (Plan.dsum-good P) (proj₁ zeros-valid) fin-le)
    where
    P = plan T zeros zeros-valid
    b = natℚ T * ℓ
    b≥0 : 0ℚ ≤ b
    b≥0 = mul-nonneg (natℚ T) ℓ (nat-nonneg T) hℓ
    fin-le : All (λ φ → φ ≤ b) (Plan.final P)
    fin-le = coord-le (Plan.final P) b b≥0 (proj₁ (Plan.final-valid P))
                      (QP.≤-trans (value-le T) H)
    eq : b + tlevel T ≡ natℚ T * (c0 + ℓ)
    eq = trans (cong (b +_) (tlevel-eq T)) (ring-t (natℚ T) ℓ c0)
