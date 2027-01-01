{-# OPTIONS --safe --without-K #-}
-- Score-compatible multipliers do not increase scored minors of rational matrices.
--
-- Setting. v is a discrete valuation on ℚ: an integer v(x) for x ≠ 0 with v(xy) = v(x) + v(y) and
-- the ultrametric law in bounded form (w ≤ v x and w ≤ v y give w ≤ v(x + y) when x + y ≠ 0).
-- Instances: the p-adic valuation (`Arithmetic.RationalValuation.vℚ`, `vℚ-*`,
-- `Arithmetic.RationalValuationUltrametric.vℚ-ultrametric`) and the trivial valuation v = 0.
-- For row scores h, column scores g and t ∈ ℕ, the score of a nonzero k-minor (I, J) of M is
--     sc(M; I, J) = Σ_a h(I a) + Σ_b g(J b) − t·v(det M_{I,J}).
-- Scores are arbitrary integers (negative values and ties allowed); t = 0 is allowed.
--
-- Results.
--   * `sum-valued`: if every term of a finite sum is 0 or has valuation ≥ w, so is the sum.
--   * `left-reach` (multiplication on the left). Let Q be p × m with
--         h′ i ≤ h j + t·v(Q i j) whenever Q i j ≠ 0.
--     For every nonzero minor (I, J) of Q·A there is K with det A_{K,J} ≠ 0 and
--         sc_{h′,g}(Q·A; I, J) ≤ sc_{h,g}(A; K, J).
--     Hence D_k(Q·A; h′, g) ≤ D_k(A; h, g) for every feasible k.
--   * `right-reach` (multiplication on the right). Let P be n × l with
--         g′ j ≤ g i + t·v(P i j) whenever P i j ≠ 0.
--     For every nonzero minor (I, J) of A·P there is K with det A_{I,K} ≠ 0 and
--         sc_{h,g′}(A·P; I, J) ≤ sc_{h,g}(A; I, K).
-- Proof of `left-reach`. Cauchy–Binet (`Matrix.Determinant.product-expansion`) writes
-- det (QA)_{I,J} = Σ_τ (∏_a Q(I a, τ a))·det A_{τ,J} over all words τ. If every nonzero term had
-- valuation > v(det (QA)_{I,J}), so would the sum (`sum-valued`), which is absurd. The search over the
-- finitely many words is decidable, so some nonzero term T_τ has v(T_τ) ≤ v(det (QA)_{I,J}). Summing the
-- entry condition over a gives Σ h′(I a) ≤ Σ h(τ a) + t·Σ v(Q(I a, τ a)), and
-- v(T_τ) = Σ v(Q(I a, τ a)) + v(det A_{τ,J}), which is the claim with K = τ. `right-reach` is
-- `left-reach` applied to transposes (`Matrix.Determinant.Transpose.det-transpose`).
-- This is the field counterpart of `Arithmetic.MinorRowOperation.multiplier-reach`, which works over ℤ
-- with valuations defined through divisibility.
-- Source: K. Murota, Matrices and Matroids for Systems Analysis, Springer 2000, §5.1 (valuated
-- Cauchy–Binet bound); the ultrametric expansion is the same as for degrees of polynomial minors.
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Q
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
module Arithmetic.RationalMinorMultiplier
  (v : (x : ℚ) → .(x ≢ 0ℚ) → ℤ)
  (v-mul : ∀ x y (nx : x ≢ 0ℚ) (ny : y ≢ 0ℚ) (nxy : x Q.* y ≢ 0ℚ) → v (x Q.* y) nxy ≡ v x nx + v y ny)
  (v-ultra : ∀ x y (nx : x ≢ 0ℚ) (ny : y ≢ 0ℚ) (ns : x Q.+ y ≢ 0ℚ) → ∀ w → w ≤ v x nx → w ≤ v y ny → w ≤ v (x Q.+ y) ns)
  where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; map)
open import Data.Vec.Properties using (tabulate-∘; tabulate∘lookup)
import Data.Integer.Properties as ZP
import Data.Rational.Properties as QP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_; ¬?)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) using (Matrix; _·_; _ᵀ; sum; sum-cong-≋)
open import Matrix.Determinant QP.+-*-commutativeRing using (Row; term; box; box-cong; D; det; det-cong; product-expansion)
open import Matrix.Determinant.Transpose QP.+-*-commutativeRing using (det-transpose)

------------------------------------------------------------------------
-- Finite integer sums and scores.

ΣF : ∀ {k} → (Fin k → ℤ) → ℤ
ΣF {zero} f = 0ℤ
ΣF {suc k} f = f fz + ΣF (λ a → f (fs a))

score : ∀ {m n k} → ℕ → (Fin m → ℤ) → (Fin n → ℤ) → (M : Matrix m n) →
  (I : Fin k → Fin m) (J : Fin k → Fin n) → .(det (λ a b → M (I a) (J b)) ≢ 0ℚ) → ℤ
score t h g M I J nz = ΣF (λ a → h (I a)) + ΣF (λ b → g (J b)) - + t * v (det (λ a b → M (I a) (J b))) nz

------------------------------------------------------------------------
-- Valuation facts.

v-cong : ∀ {x y} → x ≡ y → .(nx : x ≢ 0ℚ) → .(ny : y ≢ 0ℚ) → v x nx ≡ v y ny
v-cong refl _ _ = refl

private
  1≢0 : 1ℚ ≢ 0ℚ
  1≢0 ()

  left≢0 : ∀ {x y} → x Q.* y ≢ 0ℚ → x ≢ 0ℚ
  left≢0 {x} {y} h refl = h (QP.*-zeroˡ y)

  right≢0 : ∀ {x y} → x Q.* y ≢ 0ℚ → y ≢ 0ℚ
  right≢0 {x} {y} h refl = h (QP.*-zeroʳ x)

  cancel-self : ∀ a → a ≡ a + a → a ≡ 0ℤ
  cancel-self a e = trans (r a) (trans (cong (_- a) (sym e)) (ZP.+-inverseʳ a))
    where
    r : ∀ a → a ≡ (a + a) - a
    r = solve-∀

v-one : ∀ .(n1 : 1ℚ ≢ 0ℚ) → v 1ℚ n1 ≡ 0ℤ
v-one n1 = cancel-self (v 1ℚ 1≢0) (trans (v-cong (sym (QP.*-identityˡ 1ℚ)) 1≢0 1≢0) (v-mul 1ℚ 1ℚ 1≢0 1≢0 1≢0))

------------------------------------------------------------------------
-- Ultrametric law for finite sums: "x is 0 or has valuation ≥ w".

Above : ℤ → ℚ → Set
Above w x = (nx : x ≢ 0ℚ) → w ≤ v x nx

above-0 : ∀ w → Above w 0ℚ
above-0 w nz = ⊥-elim (nz refl)

above-+ : ∀ {w x y} → Above w x → Above w y → Above w (x Q.+ y)
above-+ {w} {x} {y} ax ay ns with x QP.≟ 0ℚ | y QP.≟ 0ℚ
... | yes refl | _ = subst (w ≤_) (v-cong (sym (QP.+-identityˡ y)) (λ e → ns (trans (QP.+-identityˡ y) e)) ns)
                       (ay (λ e → ns (trans (QP.+-identityˡ y) e)))
... | no nx | yes refl = subst (w ≤_) (v-cong (sym (QP.+-identityʳ x)) nx ns) (ax nx)
... | no nx | no ny = v-ultra x y nx ny ns w (ax nx) (ay ny)

sum-valued : ∀ {n} w (f : Fin n → ℚ) → (∀ i → Above w (f i)) → Above w (sum f)
sum-valued {zero} w f _ = above-0 w
sum-valued {suc n} w f a = above-+ (a fz) (sum-valued w (λ i → f (fs i)) (λ i → a (fs i)))

box-valued : ∀ {m d} w (F : Vec (Fin m) d → ℚ) → (∀ τ → Above w (F τ)) → Above w (box F)
box-valued {d = zero} w F a = a []
box-valued {d = suc d} w F a = sum-valued w _ (λ c → box-valued w (λ τ → F (c ∷ τ)) (λ τ → a (c ∷ τ)))

------------------------------------------------------------------------
-- Cauchy–Binet for a minor of a product.

expand-minor : ∀ {m n p k} (E : Matrix p m) (A : Matrix m n) (I : Fin k → Fin p) (J : Fin k → Fin n) →
  det (λ a b → (E · A) (I a) (J b)) ≡
    box (λ τ → term (tabulate (λ a → E (I a))) τ Q.* det (λ a b → A (lookup τ a) (J b)))
expand-minor {m} {n} {p} {k} E A I J =
  trans (trans (cong D (tabulate-∘ ρ gf)) (product-expansion (tabulate gf) B))
    (box-cong (λ τ → cong (term (tabulate gf) τ Q.*_) (sym (image τ))))
  where
  gf : Fin k → Row m
  gf a = E (I a)
  B : Fin m → Row k
  B l b = A l (J b)
  ρ : Row m → Row k
  ρ r j = sum (λ l → r l Q.* B l j)
  image : ∀ (τ : Vec (Fin m) k) → det (λ a b → A (lookup τ a) (J b)) ≡ D (map B τ)
  image τ = cong D (trans (tabulate-∘ B (lookup τ)) (cong (map B) (tabulate∘lookup τ)))

------------------------------------------------------------------------
-- Summed entry condition.

EntryCond : ∀ {m p} → ℕ → (Fin p → ℤ) → (Fin m → ℤ) → Matrix p m → Set
EntryCond t h′ h E = ∀ i j (nz : E i j ≢ 0ℚ) → h′ i ≤ h j + + t * v (E i j) nz

private
  step-arith : ∀ a b c d tt x y → a ≤ b + tt * x → c ≤ d + tt * y → a + c ≤ (b + d) + tt * (x + y)
  step-arith a b c d tt x y l1 l2 = subst (a + c ≤_) (r b d tt x y) (ZP.+-mono-≤ l1 l2)
    where
    r : ∀ b d tt x y → (b + tt * x) + (d + tt * y) ≡ (b + d) + tt * (x + y)
    r = solve-∀

entry-sum : ∀ {m p k} t (h′ : Fin p → ℤ) (h : Fin m → ℤ) (E : Matrix p m) → EntryCond t h′ h E →
  (I : Fin k → Fin p) (τ : Vec (Fin m) k) (nz : term (tabulate (λ a → E (I a))) τ ≢ 0ℚ) →
  ΣF (λ a → h′ (I a)) ≤ ΣF (λ a → h (lookup τ a)) + + t * v (term (tabulate (λ a → E (I a))) τ) nz
entry-sum t h′ h E ec I [] nz = ZP.≤-reflexive (sym (trans (cong (λ z → 0ℤ + + t * z) (v-one nz))
  (trans (cong (λ z → 0ℤ + z) (ZP.*-zeroʳ (+ t))) (ZP.+-identityʳ 0ℤ))))
entry-sum t h′ h E ec I (c ∷ τ) nz =
  subst (ΣF (λ a → h′ (I a)) ≤_)
    (cong (λ z → ΣF (λ a → h (lookup (c ∷ τ) a)) + + t * z) (sym (v-mul x y nx ny nz)))
    (step-arith (h′ (I fz)) (h c) (ΣF (λ a → h′ (I (fs a)))) (ΣF (λ a → h (lookup τ a))) (+ t) (v x nx) (v y ny) (ec (I fz) c nx) (entry-sum t h′ h E ec (λ a → I (fs a)) τ ny))
  where
  x = E (I fz) c
  y = term (tabulate (λ a → E (I (fs a)))) τ
  nx : x ≢ 0ℚ
  nx = left≢0 {x} {y} nz
  ny : y ≢ 0ℚ
  ny = right≢0 {x} {y} nz

------------------------------------------------------------------------
-- Left multiplication.

private
  words-dec : ∀ {m d} (P : Vec (Fin m) d → Set) → (∀ τ → Dec (P τ)) → Dec (∃ P)
  words-dec {d = zero} P dec with dec []
  ... | yes q = yes ([] , q)
  ... | no ¬q = no λ { ([] , q) → ¬q q }
  words-dec {m} {suc d} P dec with any? (λ a → words-dec (λ τ → P (a ∷ τ)) (λ τ → dec (a ∷ τ)))
  ... | yes (a , τ , q) = yes (a ∷ τ , q)
  ... | no ¬any = no λ { (a ∷ τ , q) → ¬any (a , τ , q) }

  final-arith : ∀ H′ H G tt a b R → + 0 ≤ tt → H′ ≤ H + tt * a → a + b ≤ R →
    H′ + G - tt * R ≤ H + G - tt * b
  final-arith H′ H G tt a b R 0≤t l1 l2 =
    subst (H′ + G - tt * R ≤_) (r H G tt a b)
      (ZP.+-mono-≤ (ZP.+-monoˡ-≤ G l1) (ZP.neg-mono-≤ (ZP.*-monoˡ-≤-nonNeg tt ⦃ nn 0≤t ⦄ l2)))
    where
    r : ∀ H G tt a b → (H + tt * a) + G - tt * (a + b) ≡ H + G - tt * b
    r = solve-∀
    nn : + 0 ≤ tt → ℤ.NonNegative tt
    nn (ℤ.+≤+ _) = _

-- The reach property: the score of (I, J) in M is dominated by a nonzero minor (K, J) of A.
LeftReach : ∀ {m n p k} (t : ℕ) (h′ : Fin p → ℤ) (h : Fin m → ℤ) (g : Fin n → ℤ) (M : Matrix p n) (A : Matrix m n)
  (I : Fin k → Fin p) (J : Fin k → Fin n) → .(det (λ a b → M (I a) (J b)) ≢ 0ℚ) → Set
LeftReach {m} {k = k} t h′ h g M A I J nz = ∃ λ (K : Fin k → Fin m) →
  ∃ λ (nK : det (λ a b → A (K a) (J b)) ≢ 0ℚ) → score t h′ g M I J nz ≤ score t h g A K J nK

left-reach : ∀ {m n p k} (t : ℕ) (h′ : Fin p → ℤ) (h : Fin m → ℤ) (g : Fin n → ℤ)
  (E : Matrix p m) (A : Matrix m n) → EntryCond t h′ h E →
  (I : Fin k → Fin p) (J : Fin k → Fin n) (nz : det (λ a b → (E · A) (I a) (J b)) ≢ 0ℚ) →
  LeftReach t h′ h g (E · A) A I J nz
left-reach {m} {n} {p} {k} t h′ h g E A ec I J nz = witness (words-dec P dec)
  where
  R = det (λ a b → (E · A) (I a) (J b))
  vR = v R nz
  rs = tabulate (λ a → E (I a))
  Mτ : Vec (Fin m) k → ℚ
  Mτ τ = det (λ a b → A (lookup τ a) (J b))
  T : Vec (Fin m) k → ℚ
  T τ = term rs τ Q.* Mτ τ
  P : Vec (Fin m) k → Set
  P τ = ∃ λ (nT : T τ ≢ 0ℚ) → v (T τ) nT ≤ vR
  dec : ∀ τ → Dec (P τ)
  dec τ with T τ QP.≟ 0ℚ
  ... | yes z = no (λ (nT , _) → nT z)
  ... | no nT with v (T τ) nT ZP.≤? vR
  ...   | yes le = yes (nT , le)
  ...   | no gt = no (λ (nT′ , le) → gt le)
  none : ¬ ∃ P → ⊥
  none ¬p = ZP.i≮i (ZP.suc[i]≤j⇒i<j (subst (λ z → ℤ.suc vR ≤ z) (v-cong (sym (expand-minor E A I J)) nB nz) bound))
    where
    each : ∀ τ → Above (ℤ.suc vR) (T τ)
    each τ nT with v (T τ) nT ZP.≤? vR
    ... | yes le = ⊥-elim (¬p (τ , nT , le))
    ... | no gt = ZP.i<j⇒suc[i]≤j (ZP.≰⇒> gt)
    nB : box T ≢ 0ℚ
    nB e = nz (trans (expand-minor E A I J) e)
    bound : ℤ.suc vR ≤ v (box T) nB
    bound = box-valued (ℤ.suc vR) T each nB
  witness : Dec (∃ P) → LeftReach t h′ h g (E · A) A I J nz
  witness (no ¬p) = ⊥-elim (none ¬p)
  witness (yes (τ , nT , le)) = lookup τ , nM ,
    final-arith (ΣF (λ a → h′ (I a))) (ΣF (λ a → h (lookup τ a))) (ΣF (λ b → g (J b))) (+ t) (v (term rs τ) nt) (v (Mτ τ) nM) vR (ℤ.+≤+ ℕ.z≤n)
      (entry-sum t h′ h E ec I τ nt)
      (subst (_≤ vR) (v-mul (term rs τ) (Mτ τ) nt nM nT) le)
    where
    nt : term rs τ ≢ 0ℚ
    nt = left≢0 {term rs τ} {Mτ τ} nT
    nM : Mτ τ ≢ 0ℚ
    nM = right≢0 {term rs τ} {Mτ τ} nT

------------------------------------------------------------------------
-- Right multiplication, by transposition.

private
  minor-transpose : ∀ {m n k} (M : Matrix m n) (I : Fin k → Fin m) (J : Fin k → Fin n) →
    det (λ a b → M (I a) (J b)) ≡ det (λ a b → (M ᵀ) (J a) (I b))
  minor-transpose M I J = sym (det-transpose (λ a b → M (I a) (J b)))

  transpose-· : ∀ {m q n} (A : Matrix m q) (B : Matrix q n) (i : Fin n) (j : Fin m) → ((A · B) ᵀ) i j ≡ ((B ᵀ) · (A ᵀ)) i j
  transpose-· A B i j = sum-cong-≋ (λ l → QP.*-comm (A j l) (B l i))

RightReach : ∀ {m n l k} (t : ℕ) (h : Fin m → ℤ) (g′ : Fin l → ℤ) (g : Fin n → ℤ) (M : Matrix m l) (A : Matrix m n)
  (I : Fin k → Fin m) (J : Fin k → Fin l) → .(det (λ a b → M (I a) (J b)) ≢ 0ℚ) → Set
RightReach {n = n} {k = k} t h g′ g M A I J nz = ∃ λ (K : Fin k → Fin n) →
  ∃ λ (nK : det (λ a b → A (I a) (K b)) ≢ 0ℚ) → score t h g′ M I J nz ≤ score t h g A I K nK

-- Column condition: g′ j ≤ g i + t·v(P i j) whenever P i j ≠ 0.
ColumnCond : ∀ {n l} → ℕ → (Fin l → ℤ) → (Fin n → ℤ) → Matrix n l → Set
ColumnCond t g′ g P = ∀ i j (nz : P i j ≢ 0ℚ) → g′ j ≤ g i + + t * v (P i j) nz

right-reach : ∀ {m n l k} (t : ℕ) (h : Fin m → ℤ) (g′ : Fin l → ℤ) (g : Fin n → ℤ)
  (A : Matrix m n) (P : Matrix n l) → ColumnCond t g′ g P →
  (I : Fin k → Fin m) (J : Fin k → Fin l) (nz : det (λ a b → (A · P) (I a) (J b)) ≢ 0ℚ) →
  RightReach t h g′ g (A · P) A I J nz
right-reach t h g′ g A P cc I J nz = finish (left-reach t g′ g h (P ᵀ) (A ᵀ) (λ i j n′ → cc j i n′) J I nzT)
  where
  eqT : det (λ a b → (A · P) (I a) (J b)) ≡ det (λ a b → ((P ᵀ) · (A ᵀ)) (J a) (I b))
  eqT = trans (minor-transpose (A · P) I J) (det-cong (λ a b → transpose-· A P (J a) (I b)))
  nzT : det (λ a b → ((P ᵀ) · (A ᵀ)) (J a) (I b)) ≢ 0ℚ
  nzT e = nz (trans eqT e)
  swap : ∀ a b c d → c ≡ d → a + b - c ≡ b + a - d
  swap a b c d e = cong₂ _-_ (ZP.+-comm a b) e
  finish : LeftReach t g′ g h ((P ᵀ) · (A ᵀ)) (A ᵀ) J I nzT → RightReach t h g′ g (A · P) A I J nz
  finish (K , nK , le) = K , nK′ ,
    subst₂ _≤_ (swap (ΣF (λ a → g′ (J a))) (ΣF (λ a → h (I a))) _ _ (cong (λ z → + t * z) (v-cong (sym eqT) nzT nz)))
               (swap (ΣF (λ a → g (K a))) (ΣF (λ a → h (I a))) _ _ (cong (λ z → + t * z) (v-cong (sym (minor-transpose A I K)) nK nK′))) le
    where
    nK′ : det (λ a b → A (I a) (K b)) ≢ 0ℚ
    nK′ e = nK (trans (sym (minor-transpose A I K)) e)
