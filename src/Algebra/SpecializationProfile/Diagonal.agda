{-# OPTIONS --safe --without-K #-}
-- The profile of a diagonal polynomial matrix with nonzero entries (`diagonal-profile`).
--
-- diag d : N × N with dᵢ ≠ 0 is presented by scaled unit rows (`Algebra.MonomialMinors.Monomial`, ι = κ = id, C = I).
-- The pivots dᵢ need not form a divisibility chain. For every Smith form of diag d:
--   rank = N, and δ j = the sum of the j smallest t-orders of d₀ … d_{N−1},
--   σ j = the j-th smallest order.
-- Minors: t^{δ j} divides every j-minor, and the minor on the j rows of smallest order has exactly this valuation
-- (`Algebra.SpecializationProfile.Monomial`).
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Diagonal {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 public
open import Algebra.MonomialMinors polyRing T using (Monomial; w)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.QuotientDiagonal polyRing using (diag)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (I)
open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Data.Fin.Base using (Fin; toℕ)
open import Fin.SelectionSort using (sorting; e)
open import Fin.InjectiveSum using () renaming (Σ to Σℕ)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P

open CommutativeRing polyRing using (_≈_; 0#; *-comm; refl)

diag-monomial : ∀ {N} (d : Fin N → Poly) → (∀ i → ¬ (d i ≈ 0#)) → Monomial (diag d) N
diag-monomial d nz = record
  { ι = λ a → a ; κ = λ a → a ; s = d ; s-nz = nz ; C = I
  ; row = λ a v → *-comm (I a v) (d a)
  ; diag = λ a b → refl
  ; outside = λ r ne v → ⊥-elim (ne r P.refl) }

-- The t-orders of the diagonal entries.
orders : ∀ {N} (d : Fin N → Poly) → (∀ i → ¬ (d i ≈ 0#)) → Fin N → ℕ
orders d nz i = w (diag-monomial d nz) i

-- `diagonal-profile`: for every Smith form r of diag d, the rank is N, δ j is the sum of the j smallest orders and
-- σ j is the j-th smallest order; `e (sorting (orders d nz))` lists the orders in increasing order.
module _ {N} (d : Fin N → Poly) (nz : ∀ i → ¬ (d i ≈ 0#)) (r : Result (diag d)) where
  diagonal-rank : R r ≡ N
  diagonal-rank = R-monomial (diag-monomial d nz) r

  diagonal-δ : ∀ j → j ≤ N → δ′ r j ≡ Σℕ j (λ t → e (sorting (orders d nz)) (toℕ t))
  diagonal-δ = δ-monomial (diag-monomial d nz) r

  diagonal-σ : ∀ j → suc j ≤ N → ord r j ≡ e (sorting (orders d nz)) j
  diagonal-σ = σ-monomial (diag-monomial d nz) r
