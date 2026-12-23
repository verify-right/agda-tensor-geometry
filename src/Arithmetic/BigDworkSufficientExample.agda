{-# OPTIONS --safe --without-K #-}
-- Dwork's lemma at work.
--  * Round trip: the ghost sequence of b_d = d satisfies the congruences (`ghost-dwork`); `dwork-construct`
--    returns a sequence with the same ghost components, which by uniqueness is b.
--  * The constant sequence g_n = 1 satisfies the congruences trivially (g_pn − g_n = 0), so it is the ghost sequence of a
--    unique integer sequence a; its first entry is a_1 = g_1 = 1.
module Arithmetic.BigDworkSufficientExample where

open import Data.Nat.Base using (ℕ; suc; _≤_; s≤s; z≤n)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_; _*_; _+_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (divides)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Arithmetic.BigDwork using (ghost; term; term-zero; ghost-top)
open import Arithmetic.BigDworkSufficient
open import Finite.SumZ using (sumZ)

b : ℕ → ℤ
b n = + n

recovered : ∀ n → 1 ≤ n → proj₁ (dwork-construct (ghost b) (ghost-dwork b)) n ≡ b n
recovered n n≥1 = sym (proj₂ (proj₂ (dwork-construct (ghost b) (ghost-dwork b))) b (λ _ _ → refl) n n≥1)

recovered-3 : proj₁ (dwork-construct (ghost b) (ghost-dwork b)) 3 ≡ + 3
recovered-3 = recovered 3 (s≤s z≤n)

one : ℕ → ℤ
one _ = + 1

one-dwork : Dwork one
one-dwork p k n pr n≥1 pk = divides (+ 0) refl

a₁ : proj₁ (dwork-construct one one-dwork) 1 ≡ + 1
a₁ = trans (sym (ZP.*-identityˡ a)) (trans (sym (ZP.+-identityˡ (+ 1 * a))) (trans (cong (_+ (+ 1 * a)) (sym (term-zero s 1))) (trans (sym (ghost-top s 1)) (proj₁ (proj₂ (dwork-construct one one-dwork)) 1 (s≤s z≤n)))))
  where s = proj₁ (dwork-construct one one-dwork)
        a = s 1
