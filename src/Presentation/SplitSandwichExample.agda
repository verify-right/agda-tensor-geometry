{-# OPTIONS --safe --without-K #-}
-- The sandwich on the split extension 0 → ℤ/p → ℤ/p ⊕ ℤ/p → ℤ/p → 0.
--
-- Types: inv A = inv C = (1), inv B = (1, 1) = inv A ⊕ inv C. The certificate of
-- `Arithmetic.ExactSequenceSandwich` holds, the lower bound α ⊕ β = μ is attained (`merge`), so the
-- type of the split extension is the lower extreme of the sandwich. Compare `Presentation.SandwichExample`,
-- where the nonsplit extension has type (2, 0) and the lower bound is strict. By itself, equality of types is
-- a statement about invariant factors, not a splitting certificate; this example is split by construction.
-- Scope: the certificate is built by hand for these types; the generic merge μ = α ⊕ β needs the bound
-- P k (α ⊕ β) ≤ P k α + P k β for the sorted merge, which is not proved here.
module Presentation.SplitSandwichExample where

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
μ = + 1 ∷ + 1 ∷ []

merge : α ⊕ β ≡ μ
merge = refl

private
  m1 : ∀ k → (+ 1) ⊓ (+ suc k) ≡ + 1
  m1 k = ZP.i≤j⇒i⊓j≡i {+ 1} {+ suc k} (+≤+ (s≤s z≤n))

  P-nil : ∀ j → P j ([] {A = ℤ}) ≡ 0ℤ
  P-nil zero = refl
  P-nil (suc j) = refl

cert : Certificate α β μ
cert = record
  { len = refl
  ; decα = [-] ; decβ = [-] ; decμ = +≤+ (s≤s z≤n) ∷ [-]
  ; nnα = +≤+ z≤n ∷ [] ; nnβ = +≤+ z≤n ∷ [] ; nnμ = +≤+ z≤n ∷ (+≤+ z≤n ∷ [])
  ; degree = refl
  ; parts = refl
  ; layer = lay
  ; genk = gen
  }
  where
  lay : ∀ k → trunc (+ k) μ ≤ᶻ trunc (+ k) α + trunc (+ k) β
  lay zero = +≤+ z≤n
  lay (suc k) = ZP.≤-reflexive (PE.cong₂ (λ u v → (u + (v + 0ℤ)) ) (m1 k) (m1 k) |> λ e → PE.trans e (PE.sym (PE.cong₂ (λ u v → (u + 0ℤ) + (v + 0ℤ)) (m1 k) (m1 k))))
    where open import Function.Base using (_|>_)
  gen : ∀ k → P k μ ≤ᶻ P k α + P k β
  gen zero = +≤+ z≤n
  gen (suc zero) = +≤+ (s≤s z≤n)
  gen (suc (suc k)) = ZP.≤-reflexive (PE.cong (λ u → + 1 + (+ 1 + u)) (P-nil k) |> λ e → PE.trans e (PE.sym (PE.cong₂ (λ u v → (+ 1 + u) + (+ 1 + v)) (P-nil (suc k)) (P-nil (suc k)))))
    where open import Function.Base using (_|>_)

open Bounds cert

lower-at-1 : P 1 (α ⊕ β) ≡ + 1
lower-at-1 = refl
