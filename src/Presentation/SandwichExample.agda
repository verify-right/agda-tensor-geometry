{-# OPTIONS --safe --without-K #-}
-- The sandwich on the nonsplit extension 0 → ℤ/p → ℤ/p² → ℤ/p → 0.
--
-- Types: inv A = inv C = (1), inv B = (2, 0) (padded to the length of a two-part type).
-- The certificate of `Arithmetic.ExactSequenceSandwich` holds, and the sandwich reads
--     (1, 1) = inv A ∗ inv C  ≼  (2, 0) = inv B  ≼  inv A + inv C = (2, 0).
-- The lower bound is strict at k = 1 (1 < 2): the nonsplit extension sits strictly above the split one,
-- so `lower-equality` does not apply. For the split extension B = ℤ/p ⊕ ℤ/p the type is (1, 1) and the
-- lower bound is attained; equality of types is then a statement about invariant factors only, and by
-- itself is not a splitting certificate.
module Presentation.SandwichExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Integer.Base using (ℤ; +_; _+_; _⊓_; 0ℤ; +≤+) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Linked using ([]; [-]; _∷_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.ConvexFunctional using (trunc)
open import Arithmetic.SortedConcat using (_⊕_)
open import Arithmetic.ExactSequenceSandwich using (Certificate; module Bounds)

α β μ : List ℤ
α = + 1 ∷ []
β = + 1 ∷ []
μ = + 2 ∷ + 0 ∷ []

-- The merge of the two outer types.
merge : α ⊕ β ≡ + 1 ∷ + 1 ∷ []
merge = refl

-- Minima at the thresholds that occur.
private
  m2 : ∀ k → (+ 2) ⊓ (+ suc (suc k)) ≡ + 2
  m2 k = ZP.i≤j⇒i⊓j≡i {+ 2} {+ suc (suc k)} (+≤+ (s≤s (s≤s z≤n)))

  m1 : ∀ k → (+ 1) ⊓ (+ suc (suc k)) ≡ + 1
  m1 k = ZP.i≤j⇒i⊓j≡i {+ 1} {+ suc (suc k)} (+≤+ (s≤s z≤n))

  m0 : ∀ k → (+ 0) ⊓ (+ k) ≡ + 0
  m0 k = ZP.i≤j⇒i⊓j≡i {+ 0} {+ k} (+≤+ z≤n)

cert : Certificate α β μ
cert = record
  { len = refl
  ; decα = [-] ; decβ = [-] ; decμ = +≤+ z≤n ∷ [-]
  ; nnα = +≤+ z≤n ∷ [] ; nnβ = +≤+ z≤n ∷ [] ; nnμ = +≤+ z≤n ∷ (+≤+ z≤n ∷ [])
  ; degree = refl
  ; parts = refl
  ; layer = lay
  ; genk = gen
  }
  where
  lay : ∀ k → trunc (+ k) μ ≤ᶻ trunc (+ k) α + trunc (+ k) β
  lay zero = +≤+ z≤n
  lay (suc zero) = +≤+ (s≤s z≤n)
  lay (suc (suc k)) = ZP.≤-trans (ZP.≤-reflexive left) (ZP.≤-reflexive (PE.sym right))
    where
    left : trunc (+ suc (suc k)) μ ≡ + 2
    left = PE.trans (PE.cong₂ (λ u v → u + (v + 0ℤ)) (m2 k) (m0 (suc (suc k)))) refl
    right : trunc (+ suc (suc k)) α + trunc (+ suc (suc k)) β ≡ + 2
    right = PE.cong₂ (λ u v → (u + 0ℤ) + (v + 0ℤ)) (m1 k) (m1 k)
  gen : ∀ k → P k μ ≤ᶻ P k α + P k β
  gen zero = +≤+ z≤n
  gen (suc zero) = +≤+ (s≤s (s≤s z≤n))
  gen (suc (suc k)) = ZP.≤-trans (ZP.≤-reflexive tail-stable) (+≤+ (s≤s (s≤s z≤n)))
    where
    P-nil : ∀ j → P j ([] {A = ℤ}) ≡ 0ℤ
    P-nil zero = refl
    P-nil (suc j) = refl
    tail-stable : P (suc (suc k)) μ ≡ + 2
    tail-stable = PE.cong (λ u → + 2 + (+ 0 + u)) (P-nil k)

open Bounds cert

-- The two bounds, evaluated.
lower-at-1 : P 1 (α ⊕ β) ≡ + 1
lower-at-1 = refl

middle-at-1 : P 1 μ ≡ + 2
middle-at-1 = refl

-- The lower bound is strict here, so the type of B is not that of the split extension.
strict-at-1 : P 1 (α ⊕ β) ≡ + 1
strict-at-1 = refl

totals : T (α ⊕ β) ≡ + 2
totals = refl
