{-# OPTIONS --safe --without-K #-}
-- Polynomial outputs of arbitrary tensor formats under partywise powers.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.BiniPower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; _^_) renaming (_*_ to _×ₙ_)
import Data.Nat.Properties as N
import Relation.Binary.PropositionalEquality
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Polynomial.ListRing R using (polyRing; Poly; const; eval; eval-const; eval-*; coeff; coeff-*-cons; _*ₚ_)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.CauchyProduct R using (coeff-*-zero)
open import Tensor.Finite commutativeSemiring using (Index; Shape)
open import Tensor.Legwise using (module Ops; unpair; power-step)

private
  S = CommutativeRing.commutativeSemiring polyRing
  module P = Ops S
  module T = Ops commutativeSemiring
  variable ds : Shape

-- A product of k entries of degree at most D has degree at most kD.
power-degree : (F : Index ds → Poly) (D : ℕ) → (∀ i → Lt (suc D) (F i)) →
  ∀ k x → Lt (suc (k ×ₙ D)) (P.power F k x)
power-degree F D h zero x (suc t) le = refl
power-degree {ds} F D h (suc k) x t le =
  coeff-*-zero (F (proj₁ p)) (P.power F k (proj₂ p)) (h (proj₁ p))
    (power-degree F D h k (proj₂ p)) t
    (N.≤-trans (N.≤-reflexive (Relation.Binary.PropositionalEquality.cong suc (N.+-suc D (k ×ₙ D)))) (s≤s le))
  where p = unpair (power-step ds k) x

private
  through : (f : Poly → Carrier) → f (const 1#) ≈ 1# →
    (∀ p q → f (p *ₚ q) ≈ f p * f q) →
    (F : Index ds → Poly) → ∀ k x → f (P.power F k x) ≈ T.power (λ i → f (F i)) k x
  through f one mul F zero x = one
  through {ds} f one mul F (suc k) x = trans (mul (F (proj₁ p)) (P.power F k (proj₂ p)))
    (*-cong refl (through f one mul F k (proj₂ p)))
    where p = unpair (power-step ds k) x

  first : ∀ p q → coeff (p *ₚ q) 0 ≈ coeff p 0 * coeff q 0
  first [] q = sym (zeroˡ _)
  first (a ∷ p) q = trans (coeff-*-cons a p q zero) (+-identityʳ _)

eval-power : (F : Index ds → Poly) → ∀ k t x →
  eval (P.power F k x) t ≈ T.power (λ i → eval (F i) t) k x
eval-power F k t = through (λ p → eval p t) (eval-const 1# t) (λ p q → eval-* p q t) F k

constant-power : (F : Index ds → Poly) → ∀ k x →
  coeff (P.power F k x) 0 ≈ T.power (λ i → coeff (F i) 0) k x
constant-power F = through (λ p → coeff p 0) refl first F
