{-# OPTIONS --safe --without-K #-}
-- Generating sums Σₐ x^{w a} of a finite family of exponents, over a commutative semiring.
--
-- `gen x w = Σ_{a : Fin R} x^{w a}`. It depends only on the multiset of exponents, and turns concatenation into
-- addition and pairwise sums into multiplication:
--   * `gen-sorted`: gen x w ≈ Σ_{j<R} x^{e j} for the sorted rearrangement e of w (`Fin.SelectionSort`);
--   * `gen-++`: gen x F ≈ gen x (F ∘ ↑ˡ) + gen x (F ∘ ↑ʳ) for F : Fin (a + b) → ℕ;
--   * `gen-⊗`: if F (combine i j) = f i + g j then gen x F ≈ gen x f · gen x g.
-- Taking the semiring of polynomials ℕ[X] and x = X gives the generating polynomial Σₐ X^{w a}; identities proved for
-- every semiring and every x hold in ℕ[X] by specialization.
open import Algebra.Bundles using (CommutativeSemiring)
module Algebra.GeneratingSum {c ℓ} (S : CommutativeSemiring c ℓ) where

open CommutativeSemiring S hiding (zero)
open import Matrix.Kronecker S using (sum; sum-cong-≋; sum-↑; sum-combine; sum-product)
open import Fin.SelectionSort using (Sorting; e; pos; rank; w-rank; rank-pos; pos-rank)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ; _↑ˡ_; _↑ʳ_; combine)
open import Function.Bundles using (mk↔ₛ′)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CMSum
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid

infixr 8 _^_
_^_ : Carrier → ℕ → Carrier
x ^ zero = 1#
x ^ suc k = x * x ^ k

^-+ : ∀ x a b → x ^ (a ℕ.+ b) ≈ x ^ a * x ^ b
^-+ x zero b = sym (*-identityˡ _)
^-+ x (suc a) b = trans (*-congˡ (^-+ x a b)) (sym (*-assoc _ _ _))

-- Σ_{j<k} f j, summed from the front like `sum`.
sumUpTo : ℕ → (ℕ → Carrier) → Carrier
sumUpTo zero f = 0#
sumUpTo (suc k) f = f 0 + sumUpTo k (λ j → f (suc j))

sumUpTo-cong : ∀ k {f g} → (∀ j → j ℕ.< k → f j ≈ g j) → sumUpTo k f ≈ sumUpTo k g
sumUpTo-cong zero h = refl
sumUpTo-cong (suc k) h = +-cong (h 0 (ℕ.s≤s ℕ.z≤n)) (sumUpTo-cong k (λ j lt → h (suc j) (ℕ.s≤s lt)))

sum-upTo : ∀ k (f : ℕ → Carrier) → sum {k} (λ j → f (toℕ j)) ≈ sumUpTo k f
sum-upTo zero f = refl
sum-upTo (suc k) f = +-cong refl (sum-upTo k (λ j → f (suc j)))

module _ (x : Carrier) where
  gen : ∀ {R} → (Fin R → ℕ) → Carrier
  gen w = sum (λ a → x ^ w a)

  gen-cong : ∀ {R} {w w′ : Fin R → ℕ} → (∀ a → w a ≡ w′ a) → gen w ≈ gen w′
  gen-cong eq = sum-cong-≋ (λ a → reflexive (P.cong (x ^_) (eq a)))

  -- gen is the sum over the sorted values.
  gen-sorted : ∀ {R} (w : Fin R → ℕ) (T : Sorting w) → gen w ≈ sumUpTo R (λ j → x ^ e T j)
  gen-sorted {R} w T = begin
    gen w ≈⟨ gen-cong (w-rank T) ⟩
    sum {R} (λ a → x ^ e T (toℕ (rank T a))) ≈⟨ CMSum.sum-permute {R} {R} (λ j → x ^ e T (toℕ j)) π ⟨
    sum {R} (λ j → x ^ e T (toℕ j)) ≈⟨ sum-upTo R (λ j → x ^ e T j) ⟩
    sumUpTo R (λ j → x ^ e T j) ∎
    where
    π = mk↔ₛ′ (rank T) (pos T) (rank-pos T) (pos-rank T)

  gen-++ : ∀ {a b} (F : Fin (a ℕ.+ b) → ℕ) → gen F ≈ gen (λ i → F (i ↑ˡ b)) + gen (λ j → F (a ↑ʳ j))
  gen-++ {a} F = sum-↑ a (λ i → x ^ F i)

  gen-⊗ : ∀ {a b} (f : Fin a → ℕ) (g : Fin b → ℕ) (F : Fin (a ℕ.* b) → ℕ) →
    (∀ i j → F (combine i j) ≡ f i ℕ.+ g j) → gen F ≈ gen f * gen g
  gen-⊗ {a} {b} f g F eq = begin
    gen F ≈⟨ sum-combine a (λ i → x ^ F i) ⟩
    sum {a} (λ i → sum {b} (λ j → x ^ F (combine i j))) ≈⟨ sum-cong-≋ {a} (λ i → sum-cong-≋ {b} (λ j →
      trans (reflexive (P.cong (x ^_) (eq i j))) (^-+ x (f i) (g j)))) ⟩
    sum {a} (λ i → sum {b} (λ j → x ^ f i * x ^ g j)) ≈⟨ sum-product {a} {b} (λ i → x ^ f i) (λ j → x ^ g j) ⟨
    gen f * gen g ∎
