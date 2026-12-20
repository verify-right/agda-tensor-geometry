{-# OPTIONS --safe --without-K #-}
-- Constructive Bini interpolation for arbitrary local polynomial maps.
-- Bini, Proposition 4.1, https://doi.org/10.1007/BF02575865
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a) and Lemma A.2.
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.Bini {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; _∷_; length; lookup; replicate; _++_)
import Data.Fin.Base as Fin
import Relation.Binary.PropositionalEquality as Eq
open import Data.Product.Base using (_,_)
open import Polynomial.ListRing R using (polyRing; Poly; const; coeff; eval; eval-const; eval-+; eval-*; eval-cong)
open import Polynomial.UnitNodeVanishing R using (Unit; Sep; Lt)
open import Tensor.Finite commutativeSemiring using (Tensor; Index; act; _≈ᵗ_)
open import Tensor.Restriction commutativeSemiring using (Restricts; restricts; restricts-congʳ; restricts-congˡ)
open import Tensor.Legwise using (module Ops)
open Ops commutativeSemiring using (power)
open import Arithmetic.CopyRestriction commutativeSemiring using (absorb-restricts; ⟨_⟩⊗_)
open import Arithmetic.RestrictionPower commutativeSemiring using (restricts-power; power-cong)
open import Arithmetic.BiniCoefficient R using (module Nodes)
open import Arithmetic.BiniPower R using (power-degree; eval-power; constant-power)
private
  PS = CommutativeRing.commutativeSemiring polyRing
  module P = Ops PS
import Tensor.Finite PS as PT
import Tensor.Naturality PS commutativeSemiring as Nat

-- At a unit node, absorb the inverse of each common factor into one leg.
private
  strip : ∀ {b d ds es} (T : Tensor (b ∷ ds)) (F : Index (d ∷ es) → Poly)
    t → Unit t → ∀ h →
    Restricts T (λ x → eval (replicate h 0# ++ F x) t) →
    Restricts T (λ x → eval (F x) t)
  strip T F t unit zero w = w
  strip T F t (u , e) (suc h) w = strip T F t (u , e) h
    (restricts-congʳ (λ x → cancel (eval (replicate h 0# ++ F x) t)) (absorb-restricts u w))
    where
    cancel : ∀ a → u * (0# + t * a) ≈ a
    cancel a = trans (*-cong refl (+-identityˡ _))
      (trans (sym (*-assoc u t a)) (trans (*-cong (trans (*-comm u t) e) refl) (*-identityˡ a)))

-- A polynomial degeneration is an exact restriction over the list
-- polynomial ring. The first h coefficients vanish on every output.
specialize : ∀ {b d ds es} (T : Tensor (b ∷ ds)) (F : Index (d ∷ es) → Poly) h →
  (M : PT.Maps (d ∷ es) (b ∷ ds)) →
  PT.act M (λ x → const (T x)) PT.≈ᵗ (λ x → replicate h 0# ++ F x) →
  ∀ t → Unit t → Restricts T (λ x → eval (F x) t)
specialize T F h M eq t unit = strip T F t unit h
  (restricts-congˡ (λ x → eval-const (T x) t)
    (restricts (Nat.map-maps f (eval-cong t) refl add mul M) (λ x → trans (sym (Nat.act-map f (eval-cong t) refl add mul M (λ y → const (T y)) x))
      (eval-cong t (eq x)))))
  where
  f = λ p → eval p t
  add = λ p q → eval-+ p q t
  mul = λ p q → eval-* p q t

-- kD+1 nodes suffice, independently of h and of the source tensor rank.
bini : ∀ {b d ds es} (T : Tensor (b ∷ ds)) (U : Tensor (d ∷ es))
  (F : Index (d ∷ es) → Poly) (h D : ℕ) →
  (∀ x → Lt (suc D) (F x)) → (∀ x → coeff (F x) 0 ≈ U x) →
  (M : PT.Maps (d ∷ es) (b ∷ ds)) →
  PT.act M (λ x → const (T x)) PT.≈ᵗ (λ x → replicate h 0# ++ F x) →
  ∀ k a (xs : List Carrier) → length xs Eq.≡ k ×ₙ D →
  Sep (a ∷ xs) → (∀ i → Unit (lookup (a ∷ xs) i)) →
  Restricts (⟨ suc (k ×ₙ D) ⟩⊗ power T k) (power U k)
bini T U F h D small leading M eq k a xs size sep units
  rewrite Eq.sym size =
  restricts-congʳ (λ x → trans (constant-power F k x) (power-cong leading k x))
    (Nodes.extract (a ∷ xs) sep (power T k) (P.power F k) bound samples Fin.zero)
  where
  bound : ∀ x → Lt (suc (length xs)) (P.power F k x)
  bound x = Eq.subst (λ t → Lt (suc t) (P.power F k x))
    (Eq.sym size) (power-degree F D small k x)
  samples : ∀ i → Restricts (power T k) (λ x → eval (P.power F k x) (lookup (a ∷ xs) i))
  samples i = restricts-congʳ (λ x → sym (eval-power F k (lookup (a ∷ xs) i) x))
    (restricts-power (specialize T F h M eq _ (units i)) k)
