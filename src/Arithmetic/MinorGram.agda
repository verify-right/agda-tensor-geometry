{-# OPTIONS --safe --without-K #-}
-- Gram determinant against the largest maximal minor.
--
-- For an integer matrix B with m rows and n columns let U = U_m(B) be the largest absolute value of an m×m
-- minor of B (`Arithmetic.MinorProductBound.minors-max`), and let c = C(n,m). Then
--   U²  ≤  det(B Bᵀ)  ≤  c·U²                                  (`gram-lower`, `gram-upper`).
-- With the gcd g = D_m(B) of the m×m minors and the primitive height H = U/g this reads g²H² ≤ det(B Bᵀ) ≤ c·g²H².
-- The statement is about the unweighted Euclidean Gram matrix B Bᵀ; it is not a bound for Gaussian frames with
-- an arbitrary positive definite weight.
-- Proof. Cauchy–Binet (`Arithmetic.MinorProductBound.cauchy-binet-minor`) gives det(B Bᵀ) = Σ_K det(B^K)² over
-- the c increasing m-subsets K of the columns, which yields the upper bound. For the lower bound every m×m
-- minor, taken over an arbitrary column selection p, is zero when sort p has a repeated letter, and otherwise
-- has absolute value at most that of the increasing minor at sort p, because the minor is alternating in p
-- (`Matrix.Determinant.Sign.sort-alternating`, with |ε| ≤ 1 from `Arithmetic.MinorFrame.ε-abs`).
-- The sum of squares dominates each increasing term.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959, Ch. I §2 (Binet–Cauchy formula).
-- This is an arithmetic statement over ℤ; `Matrix.GramPositive` proves det(BᵀB) ≥ 0 and nonvanishing but no
-- quantitative bound.
module Arithmetic.MinorGram where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _⊔_; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; lookup-map; tabulate∘lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Data.Empty using (⊥-elim)
import Algebra.Bundles
open import Algebra.Properties.CommutativeMonoid.Sum (Algebra.Bundles.CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum)
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _ᵀ; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; D; D-alternating; box; box-cong)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (Increasing; increasing?; sort; sort-alternating; sort-classify; ε; ε-repeated)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Matrix.CauchyBinet Z.+-*-commutativeRing using (increasing-weight)
open import Algebra.Alternating Z.+-*-commutativeRing using (alt-map)
open import Arithmetic.IntegerRational using (square-nonneg)
open import Arithmetic.TorsionDeterminantalDivisor using (minor; choice)
open import Arithmetic.MinorProductBound using (family-max; minors-max; minors-max-≥; count; Σinc-bound; cauchy-binet-minor)
open import Arithmetic.MinorFrame using (ε-abs; abs-select-rows-≤)

private variable m n : ℕ

------------------------------------------------------------------------
-- Nonnegative sums

≤-add-right : ∀ {x y} → + 0 ℤ.≤ y → x ℤ.≤ x ℤ.+ y
≤-add-right {x} {y} h = subst (ℤ._≤ x ℤ.+ y) (Z.+-identityʳ x) (Z.+-monoʳ-≤ x h)

≤-add-left : ∀ {x y} → + 0 ℤ.≤ x → y ℤ.≤ x ℤ.+ y
≤-add-left {x} {y} h = subst (y ℤ.≤_) (Z.+-comm y x) (≤-add-right {y} {x} h)

sum-nn : ∀ {k} (f : Fin k → ℤ) → (∀ i → + 0 ℤ.≤ f i) → + 0 ℤ.≤ sum f
sum-nn {ℕ.zero} f h = Z.≤-refl
sum-nn {ℕ.suc k} f h = Z.≤-trans (h F.zero) (≤-add-right {f F.zero} {sum (λ i → f (F.suc i))} (sum-nn (λ i → f (F.suc i)) (λ i → h (F.suc i))))

sum-≥ : ∀ {k} (f : Fin k → ℤ) → (∀ i → + 0 ℤ.≤ f i) → ∀ i → f i ℤ.≤ sum f
sum-≥ {ℕ.suc k} f h F.zero = ≤-add-right {f F.zero} {sum (λ i → f (F.suc i))} (sum-nn (λ i → f (F.suc i)) (λ i → h (F.suc i)))
sum-≥ {ℕ.suc k} f h (F.suc i) = Z.≤-trans (sum-≥ (λ i → f (F.suc i)) (λ i → h (F.suc i)) i) (≤-add-left {f F.zero} {sum (λ i → f (F.suc i))} (h F.zero))

box-nn : ∀ {n d} (G : Vec (Fin n) d → ℤ) → (∀ v → + 0 ℤ.≤ G v) → + 0 ℤ.≤ box G
box-nn {d = ℕ.zero} G h = h []
box-nn {d = ℕ.suc d} G h = sum-nn _ (λ a → box-nn (λ v → G (a ∷ v)) (λ v → h (a ∷ v)))

box-≥ : ∀ {n d} (G : Vec (Fin n) d → ℤ) → (∀ v → + 0 ℤ.≤ G v) → ∀ v → G v ℤ.≤ box G
box-≥ {d = ℕ.zero} G h [] = Z.≤-refl
box-≥ {d = ℕ.suc d} G h (a ∷ v) = Z.≤-trans (box-≥ (λ w → G (a ∷ w)) (λ w → h (a ∷ w)) v)
  (sum-≥ (λ b → box (λ w → G (b ∷ w))) (λ b → box-nn (λ w → G (b ∷ w)) (λ w → h (b ∷ w))) a)

------------------------------------------------------------------------
-- Column selections of B as row selections of Bᵀ

-- The rows of Bᵀ at the selection p.
rowsOf : Matrix n m → Vec (Fin n) m → Matrix m m
rowsOf Bt p a b = Bt (lookup p a) b

rows-link : (Bt : Matrix n m) (p : Vec (Fin n) m) → D (map Bt p) ≡ det (rowsOf Bt p)
rows-link Bt p = trans (cong D (sym (tabulate∘lookup (map Bt p))))
  (det-cong (λ a b → cong (λ f → f b) (lookup-map a Bt p)))

-- The m×m minor of B at the columns K, as the determinant of rows of Bᵀ.
dK : Matrix m n → Vec (Fin n) m → ℤ
dK B K = det (rowsOf (B ᵀ) K)

dK-minor : (B : Matrix m n) (K : Vec (Fin n) m) → dK B K ≡ det (minor B (λ a → a) (lookup K))
dK-minor B K = det-transpose (minor B (λ a → a) (lookup K))

gram-expansion : (B : Matrix m n) → det (B · (B ᵀ)) ≡ box (λ K → increasing-weight K ℤ.* (dK B K ℤ.* dK B K))
gram-expansion {m} B = trans (det-cong {m} {B · (B ᵀ)} {minor (B · (B ᵀ)) (λ a → a) (λ a → a)} (λ a b → refl))
  (trans (cauchy-binet-minor B (B ᵀ) (λ a → a) (λ a → a))
    (box-cong {d = m} (λ K → cong (increasing-weight K ℤ.*_) (cong₂ ℤ._*_ (sym (dK-minor B K)) refl))))

------------------------------------------------------------------------
-- Upper bound

gram-upper : (B : Matrix m n) → ∣ det (B · (B ᵀ)) ∣ ℕ.≤ count n m ℕ.* (minors-max B m ℕ.* minors-max B m)
gram-upper {m} {n} B = NP.≤-trans (NP.≤-reflexive (cong ∣_∣ (gram-expansion B)))
  (Σinc-bound {n} {m} (λ K → dK B K ℤ.* dK B K) {minors-max B m ℕ.* minors-max B m} λ K →
    NP.≤-trans (NP.≤-reflexive (Z.abs-* (dK B K) (dK B K))) (NP.*-mono-≤ (bnd K) (bnd K)))
  where
  bnd : ∀ K → ∣ dK B K ∣ ≤ minors-max B m
  bnd K = subst (λ x → ∣ x ∣ ≤ minors-max B m) (sym (dK-minor B K)) (minors-max-≥ B m (λ a → a) (lookup K))

------------------------------------------------------------------------
-- Lower bound

private
  weight-cases : ∀ {d} {S : Vec (Fin n) d} (dec : Dec (Increasing 0 S)) →
    (Increasing 0 S × (if does dec then + 1 else + 0) ≡ + 1) ⊎ (if does dec then + 1 else + 0) ≡ + 0
  weight-cases (yes inc) = inj₁ (inc , refl)
  weight-cases (no _) = inj₂ refl

  term-nn : (B : Matrix m n) (K : Vec (Fin n) m) → + 0 ℤ.≤ increasing-weight K ℤ.* (dK B K ℤ.* dK B K)
  term-nn B K with weight-cases (increasing? 0 K)
  ... | inj₁ (_ , w) = subst (+ 0 ℤ.≤_) (sym (trans (cong (ℤ._* (dK B K ℤ.* dK B K)) w) (Z.*-identityˡ _))) (square-nonneg (dK B K))
  ... | inj₂ w = subst (+ 0 ℤ.≤_) (sym (trans (cong (ℤ._* (dK B K ℤ.* dK B K)) w) (Z.*-zeroˡ (dK B K ℤ.* dK B K)))) (Z.≤-refl {+ 0})

  sq-abs : ∀ x → x ℤ.* x ≡ + (∣ x ∣ ℕ.* ∣ x ∣)
  sq-abs x = trans (sym (Z.0≤i⇒+∣i∣≡i (square-nonneg x))) (cong +_ (Z.abs-* x x))

  gram-nn : (B : Matrix m n) → + 0 ℤ.≤ det (B · (B ᵀ))
  gram-nn B = subst (+ 0 ℤ.≤_) (sym (gram-expansion B)) (box-nn _ (term-nn B))

  -- a natural number below a nonnegative integer is below its absolute value
  below-abs : ∀ {k} {x : ℤ} → + 0 ℤ.≤ x → + k ℤ.≤ x → k ≤ ∣ x ∣
  below-abs {k} {x} h0 h = Z.drop‿+≤+ (subst (+ k ℤ.≤_) (sym (Z.0≤i⇒+∣i∣≡i h0)) h)

  -- each increasing term is below the sum
  increasing-term : (B : Matrix m n) (S : Vec (Fin n) m) → Increasing 0 S → ∣ dK B S ∣ ℕ.* ∣ dK B S ∣ ≤ ∣ det (B · (B ᵀ)) ∣
  increasing-term {m} {n} B S inc = below-abs (gram-nn B) (subst₂ ℤ._≤_ val (sym (gram-expansion B)) (box-≥ F (term-nn B) S))
    where
    F : Vec (Fin n) m → ℤ
    F K = increasing-weight K ℤ.* (dK B K ℤ.* dK B K)
    w : increasing-weight S ≡ + 1
    w with increasing? 0 S
    ... | yes _ = refl
    ... | no ¬inc = ⊥-elim (¬inc inc)
    val : F S ≡ + (∣ dK B S ∣ ℕ.* ∣ dK B S ∣)
    val = trans (cong (ℤ._* (dK B S ℤ.* dK B S)) w) (trans (Z.*-identityˡ _) (sq-abs (dK B S)))

  -- |x| ≤ |y| gives x² ≤ y² on absolute values
  sq-mono : ∀ {a b : ℕ} → a ≤ b → a ℕ.* a ≤ b ℕ.* b
  sq-mono h = NP.*-mono-≤ h h

  sorted-relation : (B : Matrix m n) (p : Vec (Fin n) m) → dK B p ≡ ε p ℤ.* dK B (sort p)
  sorted-relation {m} B p = trans (sym (rows-link (B ᵀ) p))
    (trans (sort-alternating (alt-map (B ᵀ) (D-alternating m)) p) (cong (ε p ℤ.*_) (rows-link (B ᵀ) (sort p))))

  any-term : (B : Matrix m n) (p : Vec (Fin n) m) → ∣ dK B p ∣ ℕ.* ∣ dK B p ∣ ≤ ∣ det (B · (B ᵀ)) ∣
  any-term B p = go (sort-classify p)
    where
    rel = sorted-relation B p
    go : Increasing 0 (sort p) ⊎ _ → _
    go (inj₁ inc) = NP.≤-trans (sq-mono smaller) (increasing-term B (sort p) inc)
      where
      smaller : ∣ dK B p ∣ ≤ ∣ dK B (sort p) ∣
      smaller = subst (_≤ ∣ dK B (sort p) ∣) (sym (trans (cong ∣_∣ rel) (Z.abs-* (ε p) (dK B (sort p)))))
        (NP.≤-trans (NP.*-monoˡ-≤ ∣ dK B (sort p) ∣ (ε-abs p)) (NP.≤-reflexive (NP.*-identityˡ _)))
    go (inj₂ adj) = subst (λ x → ∣ x ∣ ℕ.* ∣ x ∣ ≤ ∣ det (B · (B ᵀ)) ∣) (sym (trans rel (trans (cong (ℤ._* dK B (sort p)) (ε-repeated p adj)) (Z.*-zeroˡ (dK B (sort p)))))) z≤n

  family-max-sq : ∀ {k} (f : Fin k → ℕ) {N} → (∀ i → f i ℕ.* f i ≤ N) → family-max f ℕ.* family-max f ≤ N
  family-max-sq {ℕ.zero} f h = z≤n
  family-max-sq {ℕ.suc k} f {N} h with NP.⊔-sel (f F.zero) (family-max (λ i → f (F.suc i)))
  ... | inj₁ eq = subst (λ x → x ℕ.* x ≤ N) (sym eq) (h F.zero)
  ... | inj₂ eq = subst (λ x → x ℕ.* x ≤ N) (sym eq) (family-max-sq (λ i → f (F.suc i)) (λ i → h (F.suc i)))

-- U² ≤ det(B Bᵀ).
gram-lower : (B : Matrix m n) → minors-max B m ℕ.* minors-max B m ≤ ∣ det (B · (B ᵀ)) ∣
gram-lower {m} {n} B = family-max-sq {m ℕ.^ m} _ λ i → family-max-sq {n ℕ.^ m} _ λ j → entry (choice m m i) (choice n m j)
  where
  entry : (i : Fin m → Fin m) (j : Fin m → Fin n) → ∣ det (minor B i j) ∣ ℕ.* ∣ det (minor B i j) ∣ ≤ ∣ det (B · (B ᵀ)) ∣
  dK-tab : (j : Fin m → Fin n) → dK B (tabulate j) ≡ det (minor B (λ a → a) j)
  dK-tab j = trans (dK-minor B (tabulate j)) (det-cong {m} (λ a b → cong (B a) (lookup∘tabulate j b)))
  entry i j = NP.≤-trans (sq-mono (NP.≤-trans (abs-select-rows-≤ (minor B (λ a → a) j) i)
      (NP.≤-reflexive (sym (cong ∣_∣ (dK-tab j))))))
    (any-term B (tabulate j))

-- Both bounds together.
gram-comparison : (B : Matrix m n) →
  (minors-max B m ℕ.* minors-max B m ≤ ∣ det (B · (B ᵀ)) ∣) × (∣ det (B · (B ᵀ)) ∣ ≤ count n m ℕ.* (minors-max B m ℕ.* minors-max B m))
gram-comparison B = gram-lower B , gram-upper B
