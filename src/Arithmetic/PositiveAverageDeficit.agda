{-# OPTIONS --safe --without-K #-}
-- Summed deficits of the positive-part average.
--
-- Arithmetic.PositiveAverage.Forward builds a run of T forward steps from a
-- state x. This module builds the same run and also records, for every step,
-- the block deficits u (the Response.u values of the composition used at that
-- step). Write c = d + η. The bound proved here is, for the run from x = 0
-- with terminal state f and cumulative deficit D = Σ_t u_t (coordinatewise):
--
--   Tri (T·c) D x f :  D_i + x_i ≤ f_i + T·c  for every coordinate i.
--
-- Each step satisfies u_i ≤ y_i + c (Shift): clipping does not increase the
-- error of the raw value, and y_i = clip(raw_i) − d. The advanced state
-- x′ = pos(x + y) satisfies x + y ≤ x′ (Lift). Induction on the plan gives Tri.
--
-- Final bound (deficit-bound): if T·m·(B+d)² ≤ (Tℓ)², then
--
--   Σ_t u_{t,i} ≤ T(d + η + ℓ)     for every coordinate i.
--
-- The proof uses PositiveRunCount.run-count for Σ f_i² ≤ T m (B+d)², and the
-- square comparison f_i ≤ Tℓ for nonnegative f_i.

module Arithmetic.PositiveAverageDeficit where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; zipWith; length; replicate)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.List.Properties as LP using (length-map)
open import Data.Nat.Base using (ℕ; zero; suc; pred)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; toWitness)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)

open import Arithmetic.MassRound using (sumℚ; sumℕ; sum-scale)
import Arithmetic.MassRoundSharp as MRS
open MRS using (sharp; sharp-sum)
open import Arithmetic.NatRational using (natℚ; nat-zero; nat-suc; nat-nonneg)
open import Arithmetic.PositiveAdvance using (Steps; old; pos-nonneg)
open import Arithmetic.PositiveBound using (InBound)
open import Arithmetic.PositiveIncrement using (cross; base)
open import Arithmetic.PositivePartSquare using (pos; pos-yes; pos-no)
open import Arithmetic.PositiveRun using (Run; value; stop; extend; extend-value)
open import Arithmetic.PositiveRunCount using (run-count)
open import Arithmetic.PositiveAverageBlock using (clip; clip-close; abs-bound; clipD; dotℚ; errs; block-sum; aligned-of)
open import Arithmetic.PositiveAverage using
  ( Response; zipP; sqP; triples; triples-first; base-proj; rep-len
  ; rep-ℕ-sum; rep-all; sqP-zeros; zero-all; cross-zero; zip-len; map-proj1-zip; nonneg-map
  ; alignedFrom; all-clip; all-shift; zip-inBound; shifted; shifted-len
  ; recipPos; recip-inv; recip-nonneg; mul-nonneg; mul-all; half-le
  ; errs-eq; sharp-len; dX-zero; ringA; ringB; ringC; sumℚ-nonneg; pos0
  ; cross-lin; dotℚ-scale )

------------------------------------------------------------------------
-- Pointwise relations on three or two lists. Each constructor fixes the
-- lengths, so length mismatches are impossible by typing.

-- u_i ≤ y_i + c for every coordinate.
data Shift (c : ℚ) : List ℚ → List ℚ → Set where
  snil  : Shift c [] []
  scons : ∀ {u y us ys} → u ≤ y + c → Shift c us ys → Shift c (u ∷ us) (y ∷ ys)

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

ring-r1 : ∀ b η → (- η) + (b + η) ≡ b
ring-r1 = solve-∀

ring-r2 : ∀ a b η → (a - b) + (b + η) ≡ a + η
ring-r2 = solve-∀

ring-c : ∀ a d η → a + η ≡ (a + (- d)) + (d + η)
ring-c = solve-∀

ring-suc : ∀ a c → (a + 1ℚ) * c ≡ a * c + c
ring-suc = solve-∀

ring-t : ∀ a l c → a * l + a * c ≡ a * (c + l)
ring-t = solve-∀

-- Addition is monotone; the arguments are explicit to keep unification cheap.
add-mono : ∀ a b c d → a ≤ b → c ≤ d → a + c ≤ b + d
add-mono _ _ _ _ h k = QP.+-mono-≤ h k

-- -η ≤ a − b gives b ≤ a + η.
rearr : ∀ a b η → - η ≤ a - b → b ≤ a + η
rearr a b η h = QP.≤-trans (QP.≤-reflexive (sym (ring-r1 b η)))
                  (QP.≤-trans (add-mono (- η) (a - b) (b + η) (b + η) h QP.≤-refl) (QP.≤-reflexive (ring-r2 a b η)))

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

  c0 : ℚ
  c0 = d + η

  -- Cumulative level of T steps.
  tlevel : ℕ → ℚ
  tlevel zero = 0ℚ
  tlevel (suc T) = tlevel T + c0

  tlevel-eq : ∀ T → tlevel T ≡ natℚ T * c0
  tlevel-eq zero = sym (trans (cong (_* c0) nat-zero) (QP.*-zeroˡ c0))
  tlevel-eq (suc T) =
    trans (cong (_+ c0) (tlevel-eq T)) (sym (trans (cong (_* c0) (nat-suc T)) (ring-suc (natℚ T) c0)))

  Valid : List ℚ → Set
  Valid x = All (0ℚ ≤_) x × (length x ≡ suc m₀)

  -- Deficits of a composition k: u_i ≤ y_i + c0 with y = shifted clipped raw values.
  shift-of : ∀ us raws → length us ≡ length raws →
             All (λ z → ∣ z ∣ ≤ B) us → All (λ z → ∣ z ∣ ≤ η) (zipWith _-_ raws us) →
             Shift c0 us (shifted B d raws)
  shift-of [] [] _ _ _ = snil
  shift-of (u ∷ us) (r ∷ raws) len (ub ∷ₐ ubs) (cl ∷ₐ cls) =
    scons (coord-shift u r (proj₁ (abs-bound ub)) (proj₂ (abs-bound ub))
                           (proj₁ (abs-bound cl)) (proj₂ (abs-bound cl)))
          (shift-of us raws (cong pred len) ubs cls)
    where
    coord-shift : ∀ u r → - B ≤ u → u ≤ B → - η ≤ r - u → r - u ≤ η →
                  u ≤ (clip B r + (- d)) + c0
    coord-shift u r lo hi lo' hi' =
      QP.≤-trans (rearr (clip B r) u η (proj₁ (clip-close B η u r 0≤η lo hi lo' hi'
                                                ((- B) QP.≤? r) (r QP.≤? B))))
                 (QP.≤-reflexive (ring-c (clip B r) d η))
  shift-of [] (_ ∷ _) () _ _
  shift-of (_ ∷ _) [] () _ _

  shifted-shift : (kk : List ℕ) (σ : sumℕ kk ≡ K) (len : length kk ≡ suc m₀) →
                  Shift c0 (Response.u resp kk σ len) (shifted B d (Response.raw resp kk σ len))
  shifted-shift kk σ len =
    shift-of (Response.u resp kk σ len) (Response.raw resp kk σ len)
             (trans (Response.u-len resp kk σ len) (sym (Response.raw-len resp kk σ len)))
             (Response.u-abs resp kk σ len) (Response.close resp kk σ len)

  -- The forward step at x: shifted deficits y, cross(x, y) ≤ 0, and the step deficits u.
  record Choice (x : List ℚ) : Set where
    field
      y        : List ℚ
      y-len    : length y ≡ suc m₀
      bnd      : All (InBound (B + d)) (zipP x y)
      cross-le : cross (zipP x y) ≤ 0ℚ
      du       : List ℚ
      shift    : Shift c0 du y

  spike : List ℕ
  spike = K ∷ replicate m₀ 0

  spike-sum : sumℕ spike ≡ K
  spike-sum = trans (cong (K ℕ.+_) (rep-ℕ-sum m₀)) (ℕP.+-identityʳ K)

  spike-len : length spike ≡ suc m₀
  spike-len = cong suc (rep-len {ℕ} m₀ 0)

  zeroChoice : (x : List ℚ) → All (0ℚ ≤_) x → length x ≡ suc m₀ → sumℚ x ≤ 0ℚ → Choice x
  zeroChoice x nn len X≤0 = record
    { y = shifted B d raw₀
    ; y-len = trans (shifted-len B d raw₀) (Response.raw-len resp spike spike-sum spike-len)
    ; bnd = zip-inBound x (shifted B d raw₀) (all-shift B d (map (clip B) raw₀) 0≤d (all-clip B raw₀ 0≤B))
    ; cross-le = QP.≤-reflexive (cross-zero x (shifted B d raw₀) (zero-all nn X≤0))
    ; du = Response.u resp spike spike-sum spike-len
    ; shift = shifted-shift spike spike-sum spike-len
    }
    where
    raw₀ = Response.raw resp spike spike-sum spike-len

  posChoice : (x : List ℚ) → All (0ℚ ≤_) x → length x ≡ suc m₀ → 0ℚ < sumℚ x → Choice x
  posChoice x nn len X>0 = record
    { y = y₁
    ; y-len = trans (shifted-len B d vr) (Response.raw-len resp kk σ lenK)
    ; bnd = zip-inBound x y₁ (all-shift B d (map (clip B) vr) 0≤d (all-clip B vr 0≤B))
    ; cross-le = QP.≤-trans (QP.≤-reflexive crossEq)
                   (QP.≤-trans (QP.+-monoˡ-≤ ((- d) * sumℚ x) H5)
                               (QP.≤-reflexive (dX-zero d (sumℚ x))))
    ; du = uu
    ; shift = shifted-shift kk σ lenK
    }
    where
    X = sumℚ x
    q = recipPos X X>0
    qnn = recip-nonneg X X>0
    p = map (q *_) x
    pnn = mul-all q x qnn nn
    Σp : sumℚ p ≡ 1ℚ
    Σp = trans (sum-scale q x) (recip-inv X X>0)
    lenp : length p ≡ suc m₀
    lenp = trans (length-map _ x) len
    kk = sharp K p pnn Σp
    σ = sharp-sum K p pnn Σp
    lenK : length kk ≡ suc m₀
    lenK = trans (sharp-len K p pnn Σp) lenp
    uu = Response.u resp kk σ lenK
    vr = Response.raw resp kk σ lenK
    v = map (clip B) vr
    aa = map (natℚ K *_) p
    errsB : errs aa kk ≤ natℚ (suc m₀)
    errsB = QP.≤-trans (QP.≤-reflexive (errs-eq K p pnn kk))
              (QP.≤-trans (proj₂ (MRS.sharp-err K p pnn Σp))
                (QP.≤-trans (QP.≤-reflexive (cong (λ t → natℚ t * ½) lenp)) (half-le (suc m₀))))
    sumκ : natℚ (sumℕ kk) * η ≡ natℚ K * η
    sumκ = cong (λ t → natℚ t * η) σ
    lk : length kk ≡ length aa
    lk = trans lenK (sym (trans (length-map _ p) lenp))
    lu : length uu ≡ length kk
    lu = trans (Response.u-len resp kk σ lenK) (sym lenK)
    lr : length vr ≡ length uu
    lr = trans (Response.raw-len resp kk σ lenK) (sym (Response.u-len resp kk σ lenK))
    blk = block-sum 0≤η 0≤B (aligned-of aa kk uu vr lk lu lr
            (Response.u-abs resp kk σ lenK) (Response.close resp kk σ lenK))
    blk≤ : dotℚ aa v ≤ (c + natℚ K * η) + B * natℚ (suc m₀)
    blk≤ = QP.≤-trans blk
             (QP.+-mono-≤ (QP.+-mono-≤ (Response.u-dot resp kk σ lenK) (QP.≤-reflexive sumκ))
                          (QP.*-monoˡ-≤-nonNeg B {{nonNegative 0≤B}} errsB))
    H1 : dotℚ aa v ≤ natℚ K * d
    H1 = QP.≤-trans blk≤ (QP.≤-reflexive (trans (ringA c (natℚ K * η) (B * natℚ (suc m₀))) (sym hd)))
    S = dotℚ x v
    scaleEq : dotℚ aa v ≡ natℚ K * (q * S)
    scaleEq = trans (dotℚ-scale (natℚ K) p v) (cong (natℚ K *_) (dotℚ-scale q x v))
    H2 : natℚ K * (q * S) ≤ natℚ K * d
    H2 = QP.≤-trans (QP.≤-reflexive (sym scaleEq)) H1
    H3 : X * (natℚ K * (q * S)) ≤ X * (natℚ K * d)
    H3 = QP.*-monoˡ-≤-nonNeg X {{nonNegative (QP.<⇒≤ X>0)}} H2
    H4 : natℚ K * S ≤ natℚ K * (d * X)
    H4 = QP.≤-trans (QP.≤-reflexive (sym (trans (ringB X (natℚ K) q S)
                        (trans (cong (natℚ K * S *_) (recip-inv X X>0)) (QP.*-identityʳ (natℚ K * S))))))
           (QP.≤-trans H3 (QP.≤-reflexive (ringC X (natℚ K) d)))
    H5 : S ≤ d * X
    H5 = QP.*-cancelˡ-≤-pos (natℚ K) {{positive Kpos}} H4
    y₁ = shifted B d vr
    lenV : length v ≡ length x
    lenV = trans (length-map _ vr) (trans (Response.raw-len resp kk σ lenK) (sym len))
    crossEq : cross (zipP x y₁) ≡ S + (- d) * X
    crossEq = cross-lin (- d) x v nn lenV

  choose : (x : List ℚ) → Valid x → Choice x
  choose x (nn , len) with sumℚ x QP.≤? 0ℚ
  ... | yes X≤0 = zeroChoice x nn len X≤0
  ... | no ¬X≤0 = posChoice x nn len (QP.≰⇒> ¬X≤0)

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

  mutual
    plan : (T : ℕ) (x : List ℚ) → Valid x → Plan T x
    plan zero x vx = record
      { steps = triples x
      ; run = stop (triples x)
      ; first = triples-first x
      ; final = x
      ; final-valid = vx
      ; value-sq = trans (base-proj (old (triples x))) (cong sqP (triples-first x))
      ; dsum = replicate (length x) 0ℚ
      ; dsum-good = tri-zero x
      }
    plan (suc T) x vx = planStep T x vx (choose x vx)

    planStep : (T : ℕ) (x : List ℚ) → Valid x → Choice x → Plan (suc T) x
    planStep T x (nn , len) ch = record
      { steps = proj₁ ext
      ; run = proj₂ (proj₂ ext)
      ; first = trans (cong (map proj₁) (proj₁ (proj₂ ext))) (map-proj1-zip x y lenY)
      ; final = Plan.final tl
      ; final-valid = Plan.final-valid tl
      ; value-sq = trans (extend-value ps (Plan.steps tl) al bnd cross-le (Plan.run tl))
                         (Plan.value-sq tl)
      ; dsum = zipWith _+_ du (Plan.dsum tl)
      ; dsum-good = step-tri shift (pos-lift x y lenY) (Plan.dsum-good tl)
      }
      where
      open Choice ch
      lenY : length y ≡ length x
      lenY = trans y-len (sym len)
      ps = zipWith _,_ x y
      x' = map (λ p → pos (proj₁ p + proj₂ p)) ps
      x'valid : Valid x'
      x'valid = nonneg-map ps , trans (length-map _ ps) (trans (zip-len x y lenY) len)
      tl = plan T x' x'valid
      al = alignedFrom ps (Plan.steps tl) (sym (Plan.first tl))
      ext = extend ps (Plan.steps tl) al bnd cross-le (Plan.run tl)

  zeros : List ℚ
  zeros = replicate (suc m₀) 0ℚ

  zeros-valid : Valid zeros
  zeros-valid = rep-all (suc m₀) , rep-len {ℚ} (suc m₀) 0ℚ

  Bd≥0 : 0ℚ ≤ B + d
  Bd≥0 = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ 0ℚ))) (QP.+-mono-≤ 0≤B 0≤d)

  -- The plan from zero: Σ_i f_i² ≤ T m (B+d)² and the cumulative deficits D with
  -- D_i ≤ f_i + T c0, where f is the terminal state.
  value-le : (T : ℕ) → sqP (Plan.final (plan T zeros zeros-valid))
               ≤ natℚ (T ℕ.* suc m₀) * ((B + d) * (B + d))
  value-le T = QP.≤-trans (QP.≤-reflexive (sym (Plan.value-sq P)))
                 (QP.≤-trans (run-count Bd≥0 (Plan.run P))
                   (QP.≤-reflexive (trans (cong₂ _+_ baseZero (cong (λ t → natℚ (T ℕ.* t) * ((B + d) * (B + d))) lenOld))
                                          (QP.+-identityˡ _))))
    where
    P = plan T zeros zeros-valid
    baseZero : base (old (Plan.steps P)) ≡ 0ℚ
    baseZero = trans (base-proj (old (Plan.steps P))) (trans (cong sqP (Plan.first P)) (sqP-zeros (suc m₀)))
    lenOld : length (old (Plan.steps P)) ≡ suc m₀
    lenOld = trans (sym (length-map proj₁ (old (Plan.steps P))))
                   (trans (cong length (Plan.first P)) (rep-len {ℚ} (suc m₀) 0ℚ))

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
