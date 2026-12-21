{-# OPTIONS --safe --without-K #-}
-- Node powers on one paired diagonal, including the centre label.
--
-- VandermondeInverse.pw and the semiring power _^_ in
-- SquareCentrePolynomial.Centre.amplitude obey the same recursion:
-- x^0 = 1 and x^(suc n) = x * x^n. The semiring power is iteration in
-- the multiplicative monoid, x ^ n = n × x, so the two functions agree
-- by induction on the exponent (pw-^). They are not one definition.
--
-- The node part of the paired vertices a and a′ is
-- ℓ^(n − h + v₁) · ℓ^(n − v₂). Times the centre power ℓ^g this is ℓ
-- raised to filter-power n h v₁ v₂ g, the power of lookup inside
-- SquareFilterSum.Nodes.factorˡ. The diagonal b, b′ gives factorʳ.
-- Exponents add by EqualitySelector.pw-+. The Vandermonde weight
-- N(2n, j) stands outside both sides, so the weighted product is the factor.
--
-- Eto, Theorem 7.8, the values of T_C.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareNodePowers {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; refl; sym; trans; *-cong; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length; lookup)
import Data.Nat.Base as Nat
open Nat using (ℕ; _+_; _∸_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Arithmetic.VandermondeInverse R using (pw; N)
open import Arithmetic.EqualitySelector R using (pw-+)
open import Arithmetic.SquareFilterExponent using (filter-power)
open import Arithmetic.SquareFilterSum using (module Diagonals)

-- pw x n ≈ x ^ n.
pw-^ : ∀ x n → pw x n ≈ x ^ n
pw-^ x Nat.zero    = refl
pw-^ x (Nat.suc n) = *-cong refl (pw-^ x n)

-- The product of two node powers, times the centre power x^g.
node-powers : ∀ x a b g → pw x a * pw x b * (x ^ g) ≈ pw x (a + b + g)
node-powers x a b g =
  trans (*-cong refl (sym (pw-^ x g)))
  (trans (*-cong (sym (pw-+ x a b)) refl)
         (sym (pw-+ x (a + b) g)))

-- a and a′, times ℓ^g, contribute the power inside factorˡ.
nodeˡ : ∀ x n h v₁ v₂ g →
  pw x ((n ∸ h) + v₁) * pw x (n ∸ v₂) * (x ^ g)
    ≈ pw x (filter-power n h v₁ v₂ g)
nodeˡ x n h v₁ v₂ g = node-powers x ((n ∸ h) + v₁) (n ∸ v₂) g

-- b and b′, times m^g′, contribute the power inside factorʳ.
nodeʳ : ∀ x n k u₁ u₂ g′ →
  pw x ((n ∸ k) + u₁) * pw x (n ∸ u₂) * (x ^ g′)
    ≈ pw x (filter-power n k u₁ u₂ g′)
nodeʳ x n k u₁ u₂ g′ = node-powers x ((n ∸ k) + u₁) (n ∸ u₂) g′

-- The same products with the node weight N(2n, j) are the factors.
module Factors (as : List Carrier) (sep : Sep as) (n : ℕ)
               (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 Nat.* n)
               (enough : 4 Nat.* n Nat.< length as) where
  open Diagonals R using (module Nodes)
  open Nodes as sep n centre centre≡ enough using (factorˡ; factorʳ)

  atˡ : ∀ h v₁ v₂ g j →
    N as sep centre j *
      (pw (lookup as j) ((n ∸ h) + v₁) * pw (lookup as j) (n ∸ v₂) *
        (lookup as j ^ g))
      ≈ factorˡ h v₁ v₂ g j
  atˡ h v₁ v₂ g j = *-cong refl (nodeˡ (lookup as j) n h v₁ v₂ g)

  atʳ : ∀ k u₁ u₂ g′ j →
    N as sep centre j *
      (pw (lookup as j) ((n ∸ k) + u₁) * pw (lookup as j) (n ∸ u₂) *
        (lookup as j ^ g′))
      ≈ factorʳ k u₁ u₂ g′ j
  atʳ k u₁ u₂ g′ j = *-cong refl (nodeʳ (lookup as j) n k u₁ u₂ g′)
