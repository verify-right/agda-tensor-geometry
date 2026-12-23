{-# OPTIONS --safe --without-K #-}
-- Examples for `Matrix.SparseFactor` over ℤ.
--   M = [[1, 6], [1, 1]] = (1,1)ᵀ·(1,1) + 5·e₀₁ is `SF 1 1`.
--   M∘M is `SF 1 2` (law `hadamard-Tot`); its sparse part has entry 5·6 + 1·5 = 35 at (0,1).
--   M·M is `SF 2 1`, Mᵀ is `SF 1 1`.
--   Selecting the same column twice (a non-injective column map) turns one sparse entry into two, so the budget
--   1 fails for the selected 1 × 2 matrix [5, 5] (`dup-not-SF₀₁`).
module Matrix.SparseFactorExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s; _+_; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Relation.Nullary.Decidable using (yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) using (Matrix; _·_; _ᵀ)
open import Matrix.SparseFactor ℤP.+-*-commutativeRing

M : Matrix 2 2
M zero zero = + 1
M zero (suc zero) = + 6
M (suc zero) zero = + 1
M (suc zero) (suc zero) = + 1

ex : SF 1 1 M
ex = record
  { S = λ { zero (suc zero) → + 5 ; _ _ → + 0 }
  ; U = λ _ _ → + 1 ; V = λ _ _ → + 1
  ; L = (zero , suc zero) ∷ []
  ; bud = s≤s z≤n
  ; off = λ { zero zero nin → refl ; zero (suc zero) nin → contradiction (here refl) nin
            ; (suc zero) zero nin → refl ; (suc zero) (suc zero) nin → refl }
  ; eq = λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl } }

-- Law instances.
ex-hadamard : SF (1 * 1) (1 + 1) (M ∘ₕ M)
ex-hadamard = hadamard-Tot ex ex

ex-product : SF (1 + 1) (1 * 1) (M · M)
ex-product = mult-Tot ex ex

ex-transpose : SF 1 1 (M ᵀ)
ex-transpose = transpose-Tot ex

-- The sparse part of M∘M at (0,1) is 5·6 + (1·1)·5 = 35.
hadamard-sparse-entry : S ex-hadamard zero (suc zero) ≡ + 35
hadamard-sparse-entry = refl

-- Dense composition: the support budget grows by the number of rows of P.
P3 : Matrix 3 2
P3 _ _ = + 1

ex-dense : SF 1 (1 * 3) (P3 · M)
ex-dense = dense-compose P3 ex

-- Non-injective selection does not preserve the budget: [5] is `SF 0 1`, but [5, 5] is not.
N : Matrix 1 2
N _ _ = + 5

private
  contra : + 5 ≡ + 0 → ⊥
  contra ()

  nz : (X : SF 0 1 N) → ∀ j → S X zero j ≡ + 0 → ⊥
  nz X j e = contra (trans (eq X zero j) (cong (λ z → z Data.Integer.Base.+ + 0) e))

  inL : (X : SF 0 1 N) (j : Fin 2) → (zero , j) ∈ L X
  inL X j with (zero , j) ∈? L X
    where open import Data.List.Membership.DecPropositional (_≟ₚ_ {1} {2}) using (_∈?_)
  ... | yes h = h
  ... | no n = contradiction (off X zero j n) (nz X j)

  single : (X : SF 0 1 N) → ∀ {a b} → a ∈ L X → b ∈ L X → a ≡ b
  single X {a} {b} ha hb with L X | bud X | ha | hb
  ... | x ∷ [] | _ | here e | here e′ = trans e (Relation.Binary.PropositionalEquality.sym e′)
  ... | x ∷ [] | _ | here e | there ()
  ... | x ∷ [] | _ | there () | _
  ... | x ∷ y ∷ _ | s≤s () | _ | _

dup-not-SF₀₁ : SF 0 1 N → ⊥
dup-not-SF₀₁ X with single X (inL X zero) (inL X (suc zero))
... | ()
