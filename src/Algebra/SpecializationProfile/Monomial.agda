{-# OPTIONS --safe --without-K #-}
-- The specialization profile of a polynomial matrix presented by scaled unit rows.
--
-- Let M : m × n over K[t] be presented as in `Algebra.MonomialMinors.Monomial` with Rk nonzero scalars sₐ of t-orders
-- wₐ, and let e be the nondecreasing rearrangement of w (`Fin.SelectionSort.sorting`). For every Smith form r of M:
--   * `R-monomial`: the rank of r is Rk;
--   * `δ-monomial`: δ j = e 0 + … + e (j−1), the sum of the j smallest orders, for j ≤ Rk;
--   * `σ-monomial`: σ j = e j for j < Rk.
-- So the t-orders of the invariant factors are the orders wₐ in increasing order, although the pivots sₐ need not form a
-- divisibility chain (diag(t, t+1) has orders 0, 1 and Smith form diag(1, t(t+1))).
-- Proof. The leading minor on rows ι∘g, g injective, has valuation Σ w(g u) and is divisible by t^{δ j}: δ j ≤ Σ w(g u)
-- (`leading-valuation`); with g = the first j indices of the sorted order, δ j ≤ e 0 + … + e (j−1). Conversely if
-- δ j < Σ e then t^{δ j + 1} divides all j-minors by `Algebra.MonomialMinors.divisible`, since every injective selection
-- sums to at least the j smallest values (`Fin.InjectiveSum.initial-sum-≤`); this contradicts `minor-order-sharp`.
-- The rank follows in the same way: rank < Rk contradicts a nonzero leading minor, rank > Rk contradicts `divisible`
-- for j = Rk + 1, where no injective selection exists (pigeonhole).
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3; S. Lang, Algebra, rev. 3rd ed., Ch. III §7.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Monomial {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.MonomialMinors polyRing T using (Monomial; leading; leading-nonzero; leading-valuation; divisible; w)
open import Algebra.UniformizerValuation polyRing using (πpow)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Fin.SelectionSort using (Sorting; sorting; sorting-cong; e; mono; pos; rank; pos-rank; rank-pos; w-rank)
open import Fin.InjectiveSum using (initial-sum-≤) renaming (Σ to Σℕ; Σ-cong to Σℕ-cong)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _+_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ; inject≤)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim; ⊥)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P

private
  pw = πpow T

-- Σ over the first j positions, summed from the front and from the back.
Σ-snoc : ∀ j (f : ℕ → ℕ) → Σℕ (suc j) (λ t → f (toℕ t)) ≡ Σℕ j (λ t → f (toℕ t)) + f j
Σ-snoc zero f = ℕP.+-comm (f 0) 0
Σ-snoc (suc j) f = P.trans (P.cong (f 0 +_) (Σ-snoc j (λ i → f (suc i))))
  (P.sym (ℕP.+-assoc (f 0) (Σℕ j (λ t → f (suc (toℕ t)))) (f (suc j))))

module _ {m n Rk} {M : Matrix m n} (Mo : Monomial M Rk) (r : Result M) where
  private
    module Mo′ = Monomial Mo
    ι = Mo′.ι
    κ = Mo′.κ
    S = sorting (w Mo)

  inject-inj : ∀ {a b} (le : a ≤ b) → ∀ (u v : Fin a) → inject≤ u le ≡ inject≤ v le → u ≡ v
  inject-inj le u v eq = FP.toℕ-injective (P.trans (P.sym (FP.toℕ-inject≤ u le)) (P.trans (P.cong toℕ eq) (FP.toℕ-inject≤ v le)))

  -- No injective map Fin (Rk + 1) → Fin Rk.
  no-injection : ∀ (g : Fin (suc Rk) → Fin Rk) → (∀ u v → g u ≡ g v → u ≡ v) → ⊥
  no-injection g inj with FP.pigeonhole (ℕP.n<1+n Rk) g
  ... | i , j , i<j , eq = FP.<-irrefl (inj i j eq) i<j

  R≥ : ¬ (R r < Rk)
  R≥ lt = leading-nonzero Mo (λ u → inject≤ u lt) (inject-inj lt) (minors-vanish r (λ u → ι (inject≤ u lt)) (λ u → κ (inject≤ u lt)))

  R≤ : ¬ (Rk < R r)
  R≤ lt = minor-order-sharp r (suc Rk) lt
    (divisible Mo (suc Rk) (suc (δ′ r (suc Rk))) (λ g ginj → ⊥-elim (no-injection g ginj)))

  -- The rank of every Smith form of M is Rk.
  R-monomial : R r ≡ Rk
  R-monomial = ℕP.≤-antisym (ℕP.≮⇒≥ R≤) (ℕP.≮⇒≥ R≥)

  -- The sum of the j smallest orders.
  L : ℕ → ℕ
  L j = Σℕ j (λ t → e S (toℕ t))

  δ-monomial : ∀ j → j ≤ Rk → δ′ r j ≡ L j
  δ-monomial j le = ℕP.≤-antisym upper lower
    where
    le′ : j ≤ R r
    le′ = P.subst (j ≤_) (P.sym R-monomial) le
    g : Fin j → Fin Rk
    g u = pos S (inject≤ u le)
    pos-inj : ∀ x y → pos S x ≡ pos S y → x ≡ y
    pos-inj x y eq = P.trans (P.sym (rank-pos S x)) (P.trans (P.cong (rank S) eq) (rank-pos S y))
    ginj : ∀ u v → g u ≡ g v → u ≡ v
    ginj u v eq = inject-inj le u v (pos-inj _ _ eq)
    w-pos : ∀ x → w Mo (pos S x) ≡ e S (toℕ x)
    w-pos x = P.trans (w-rank S (pos S x)) (P.cong (λ z → e S (toℕ z)) (rank-pos S x))
    sumeq : Σℕ j (λ u → w Mo (g u)) ≡ L j
    sumeq = Σℕ-cong j (λ u → P.trans (w-pos (inject≤ u le)) (P.cong (e S) (FP.toℕ-inject≤ u le)))
    upper : δ′ r j ≤ L j
    upper = P.subst (δ′ r j ≤_) sumeq
      (leading-valuation Mo g ginj (δ′ r j) (minor-order r j le′ (λ u → ι (g u)) (λ u → κ (g u))))
    bound : ∀ (lt : δ′ r j < L j) (g′ : Fin j → Fin Rk) → (∀ u v → g′ u ≡ g′ v → u ≡ v) →
      suc (δ′ r j) ≤ Σℕ j (λ u → w Mo (g′ u))
    bound lt g′ inj′ = ℕP.≤-trans lt (ℕP.≤-trans
      (initial-sum-≤ Rk j (e S) (λ a b le → mono S le) (λ u → rank S (g′ u)) rinj)
      (ℕP.≤-reflexive (Σℕ-cong j (λ u → P.sym (w-rank S (g′ u))))))
      where
      rinj : ∀ u v → rank S (g′ u) ≡ rank S (g′ v) → u ≡ v
      rinj u v eq = inj′ u v (P.trans (P.sym (pos-rank S (g′ u))) (P.trans (P.cong (pos S) eq) (pos-rank S (g′ v))))
    lower : L j ≤ δ′ r j
    lower = ℕP.≮⇒≥ (λ lt → minor-order-sharp r j le′ (divisible Mo j (suc (δ′ r j)) (bound lt)))

  -- The order of the j-th invariant factor.
  σ-monomial : ∀ j → suc j ≤ Rk → ord r j ≡ e S j
  σ-monomial j le = ℕP.+-cancelˡ-≡ (L j) _ _
    (P.trans (P.cong (_+ ord r j) (P.sym (δ-monomial j (ℕP.≤-trans (ℕP.n≤1+n j) le))))
      (P.trans (P.sym (δ-snoc (Result.normal r) j)) (P.trans (δ-monomial (suc j) le) (Σ-snoc j (e S)))))

-- The profile of a Smith form r of a matrix with Rk scaled rows of orders w, packaged.
record Profile {m n} {M : Matrix m n} (r : Result M) (Rk : ℕ) (w : Fin Rk → ℕ) : Set where
  field
    rank-eq : R r ≡ Rk
    S : Sorting w
    δ-eq : ∀ j → j ≤ Rk → δ′ r j ≡ Σℕ j (λ t → e S (toℕ t))
    σ-eq : ∀ j → suc j ≤ Rk → ord r j ≡ e S j

monomial-profile : ∀ {m n Rk} {M : Matrix m n} (Mo : Monomial M Rk) (r : Result M) → Profile r Rk (w Mo)
monomial-profile Mo r = record
  { rank-eq = R-monomial Mo r ; S = sorting (w Mo) ; δ-eq = δ-monomial Mo r ; σ-eq = σ-monomial Mo r }

profile-cong : ∀ {m n Rk} {M : Matrix m n} {r : Result M} {w w′ : Fin Rk → ℕ} → (∀ a → w a ≡ w′ a) → Profile r Rk w → Profile r Rk w′
profile-cong {w = w} {w′} eq P = record
  { rank-eq = Profile.rank-eq P ; S = sorting-cong eq (Profile.S P) ; δ-eq = Profile.δ-eq P ; σ-eq = Profile.σ-eq P }
