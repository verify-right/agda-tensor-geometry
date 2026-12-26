{-# OPTIONS --safe --without-K #-}
-- Regression: E = diag(1,4), det = 4. Saturated sublattices: 0 (rank 0, D 1), Ze1 (1, 1), Ze2 (1, 4), E (2, 4).
-- Slopes: Ze1 has the largest slope; the producer selects it, not E.
module Arithmetic.HNProducerExample where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HNProducer

data S : Set where zeroL e1 e2 top : S

rk D : S → ℕ
rk zeroL = 0
rk e1 = 1
rk e2 = 1
rk top = 2
D zeroL = 1
D e1 = 1
D e2 = 4
D top = 4

D-pos : ∀ F → 0 < D F
D-pos zeroL = s≤s z≤n
D-pos e1 = s≤s z≤n
D-pos e2 = s≤s z≤n
D-pos top = s≤s z≤n

enum : List S
enum = zeroL ∷ e1 ∷ e2 ∷ top ∷ []

complete : ∀ F → F ∈ enum
complete zeroL = here refl
complete e1 = there (here refl)
complete e2 = there (there (here refl))
complete top = there (there (there (here refl)))

open Producer rk D D-pos enum complete top 2 refl (s≤s z≤n)

selected : proj₁ select ≡ e1
selected = refl
