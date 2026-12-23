{-# OPTIONS --safe --without-K #-}
-- Example: list length as a resource. Objects are lists of naturals, a witness of grade g is a proof that
-- length ≤ g, concatenation is the closed operation (grades add), and [] is the unit.
module Algebra.ResourceObservationExample where

open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Properties as LP
open import Data.Nat.Base using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as PE using (_≡_; setoid)
open import Algebra.PoMonoid
open import Algebra.ResourceObservation

LS : _
LS = setoid (List ℕ)

lenObs : Observation LS ℕ-po _
lenObs = record
  { W = λ xs g → length xs ≤ g
  ; W-cong = λ { PE.refl p → p }
  ; relax = λ p q → ℕP.≤-trans q p }

lenAdd : Additive lenObs
lenAdd = record
  { op = _++_ ; e = [] ; op-cong = λ { PE.refl PE.refl → PE.refl }
  ; op-assoc = LP.++-assoc ; op-idˡ = λ _ → PE.refl ; op-idʳ = LP.++-identityʳ
  ; closed = record { compose = λ {x} {y} p q → PE.subst (_≤ _) (PE.sym (LP.length-++ x)) (ℕP.+-mono-≤ p q) }
  ; unit = ℕP.≤-refl ; +-assoc = ℕP.+-assoc }

open Additive lenAdd
open Algebra.ResourceObservation.Cert
open import Data.List.Base using (_∷_)

-- Folding certified lists: [1,2] with grade 2 and [3] with grade 1 give a witness of grade 3.
c₁ c₂ : Cert lenObs lenAdd
c₁ = cert (1 ∷ 2 ∷ []) 2 (ℕP.≤-refl)
c₂ = cert (3 ∷ []) 1 (ℕP.≤-refl)

fold-grade : Cert.grade (foldC lenObs lenAdd (c₁ ∷ c₂ ∷ [])) ≡ 3
fold-grade = PE.refl

fold-obj : Cert.obj (foldC lenObs lenAdd (c₁ ∷ c₂ ∷ [])) ≡ 1 ∷ 2 ∷ 3 ∷ []
fold-obj = PE.refl

-- Minimal grades are the lengths and are unique.
len-minimal : ∀ xs → Minimal lenObs xs (length xs)
len-minimal xs = record { witness = ℕP.≤-refl ; least = λ p → p }
