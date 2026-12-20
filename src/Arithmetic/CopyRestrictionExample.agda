{-# OPTIONS --safe --without-K #-}
-- Computations for `Arithmetic.CopyRestriction` over ℕ, checked by `refl`.
--
-- T(a,b) = 2a + b + 1 on two legs with alphabet {0,1}. Leg v of ⟨2⟩ ⊗ T has
-- alphabet Fin 4, where the letter 2i + y carries copy label i and letter y.
--   `agree`, `disagree`  entries of ⟨2⟩ ⊗ T: T(y) when the copy labels agree,
--                        0 otherwise;
--   `two-terms`          (E1) with A₀ = (swap, id) and A₁ = (id, id), the
--                        stacked maps send ⟨2⟩ ⊗ T to A₀T + A₁T; at (0,0)
--                        this is T(1,0) + T(0,0) = 3 + 1;
--   `weighted`           E1 with E2: weights 3 and 5 give 3·3 + 5·1 = 14;
--   `no-absorption-without-legs`
--                        on zero legs 2·⟨1⟩ is not a restriction of ⟨1⟩, so
--                        E2 needs a leg.
module Arithmetic.CopyRestrictionExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin using (#_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (_∷_; [])
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring
open import Tensor.Restriction +-*-commutativeSemiring using (Restricts; restricts; maps)
open import Arithmetic.CopyRestriction +-*-commutativeSemiring

T : Tensor (2 ∷ 2 ∷ [])
T (a , b , tt) = 2 * toℕ a + toℕ b + 1

agree : (⟨ 2 ⟩⊗ T) (# 3 , # 2 , tt) ≡ T (# 1 , # 0 , tt)
agree = refl

disagree : (⟨ 2 ⟩⊗ T) (# 1 , # 2 , tt) ≡ 0
disagree = refl

swap : Matrix 2 2
swap zero zero = 0
swap zero (suc zero) = 1
swap (suc zero) zero = 1
swap (suc zero) (suc zero) = 0

first : Fin 2 → Matrix 2 2
first zero = swap
first (suc zero) = I

F : Family 2 (2 ∷ 2 ∷ []) (2 ∷ 2 ∷ [])
F = first ∷ (λ _ → I) ∷ []

two-terms : act (stack F) (⟨ 2 ⟩⊗ T) (zero , zero , tt) ≡ 3 + (1 + 0)
two-terms = refl

weights : Fin 2 → ℕ
weights zero = 3
weights (suc zero) = 5

weighted : act (maps (weighted-copy-restricts weights F T)) (⟨ 2 ⟩⊗ T) (zero , zero , tt) ≡ 14
weighted = refl

no-absorption-without-legs : ¬ Restricts {[]} {[]} (λ _ → 1) (λ _ → 2 * 1)
no-absorption-without-legs (restricts [] p) with p tt
... | ()
