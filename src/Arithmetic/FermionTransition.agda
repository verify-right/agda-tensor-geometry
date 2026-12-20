{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.FermionTransition {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-0#≈0#; -‿distribˡ-*)
open import Arithmetic.FermionBasis
open import Arithmetic.FermionOperators R using (act)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (_∷_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

import Agda.Primitive
private variable n : ℕ

-- Describe the whole column, including its sign, independently of the observer.
grade : Bool → ℕ → ℕ → Set
grade true k l = l ≡ suc k
grade false k l = suc l ≡ k

data Column (b : Bool) (k : ℕ) (u : (State n → Carrier) → Carrier) : Set (c Agda.Primitive.⊔ ℓ) where
  blocked : (∀ f → u f ≈ 0#) → Column b k u
  single : (y : State n) → grade b k (degree y) → (a : Carrier) →
           (∀ f → u f ≈ a * f y) → Column b k u

shift : Bool → ℕ → ℕ
shift true k = suc k
shift false k = Data.Nat.Base.pred k

column : ∀ b (i : Fin n) x → Column b (degree x) (λ f → act b i f x)
column true zero (false ∷ x) = single (true ∷ x) E.refl 1# (λ f → sym (*-identityˡ _))
column false zero (true ∷ x) = single (false ∷ x) E.refl 1# (λ f → sym (*-identityˡ _))
column true zero (true ∷ x) = blocked (λ _ → refl)
column false zero (false ∷ x) = blocked (λ _ → refl)
column b (suc i) (false ∷ x) with column b i x
... | blocked z = blocked (λ f → z (λ y → f (false ∷ y)))
... | single y e a p = single (false ∷ y) e a (λ f → p (λ t → f (false ∷ t)))
column true (suc i) (true ∷ x) with column true i x
... | blocked z = blocked (λ f → trans (-‿cong (z (λ y → f (true ∷ y)))) -0#≈0#)
... | single y e a p = single (true ∷ y) (E.cong suc e) (- a)
  (λ f → trans (-‿cong (p (λ t → f (true ∷ t)))) (-‿distribˡ-* _ _))
column false (suc i) (true ∷ x) with column false i x
... | blocked z = blocked (λ f → trans (-‿cong (z (λ y → f (true ∷ y)))) -0#≈0#)
... | single y e a p = single (true ∷ y) (E.cong suc e) (- a)
  (λ f → trans (-‿cong (p (λ t → f (true ∷ t)))) (-‿distribˡ-* _ _))

output : ∀ b k l → grade b k l → l ≡ shift b k
output true k l e = e
output false .(suc l) l E.refl = E.refl
