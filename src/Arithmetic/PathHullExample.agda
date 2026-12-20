{-# OPTIONS --safe --without-K #-}
-- A triangle with an auxiliary point u on bc and z on au.
-- The mask computations are unconditional. The price comparison below
-- takes the two segment bounds and the finite price laws as inputs.
module Arithmetic.PathHullExample where

open import Arithmetic.PathHull {5} using (vertices; module Geometry)
open import Arithmetic.Intersecting {5} using (module Prices)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties using (x∈⁅y⁆⇒x≡y)
open import Data.List.Base using ([]; _∷_)
open import Data.Vec.Base using ([]; _∷_; here; there)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

private
  a b c u z : Fin 5
  a = zero
  b = suc zero
  c = suc (suc zero)
  u = suc (suc (suc zero))
  z = suc (suc (suc (suc zero)))

  A : Subset 5
  A = vertices a (b ∷ c ∷ [])

repeated : vertices a (b ∷ c ∷ b ∷ []) ≡ A
repeated = refl

without-auxiliary : A ∪ ⁅ z ⁆ ≡ inside ∷ inside ∷ inside ∷ outside ∷ inside ∷ []
without-auxiliary = refl

private
  module P = Prices N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans N.+-mono-≤

module Triangle (δ : Subset 5 → ℕ) (sub : P.Intersecting δ)
  (point : ∀ i → δ ⁅ i ⁆ ≡ 0)
  (grows : ∀ {I J} → Nonempty I → I ⊆ J → δ I ≤ δ J) where

  private
    module G = Geometry N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans
      N.+-mono-≤ δ sub point grows
    module E = G.Closure.Exact (λ B _ → N.+-cancelʳ-≤ (δ B)) N.≤-antisym

  walk : δ A ≤ G.d a b + (G.d b c + 0)
  walk = G.path a (b ∷ c ∷ [])

  interior : G.Between b u c → G.Between a z u → δ (A ∪ ⁅ z ⁆) ≡ δ A
  interior bc au = E.hull-invariant A ⁅ z ⁆ (a , here)
    (λ h → subst (G.Hull A) (sym (x∈⁅y⁆⇒x≡y z h)) tree)
    where
    tree : G.Hull A z
    tree = G.segment {A} {a} {z} {u} (G.given here)
      (G.segment {A} {b} {u} {c} (G.given (there here)) (G.given (there (there here))) bc) au
