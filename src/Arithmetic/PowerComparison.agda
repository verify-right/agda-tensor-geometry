{-# OPTIONS --safe --without-K #-}
-- Polynomial loss in Eto 3.5(a) and in power restrictions.
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- Work in a semiring of nonnegative values. Reflecting a positive
-- power only requires order reflection, never computation of a root.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.PowerComparison {p r o} (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where

open import Arithmetic.LinearOverhead +-commutativeMonoid _≤_ ref chain mono using (Archimedean)
open import Arithmetic.PolynomialFactor using (absorb)
open import Data.Nat.Base as N using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as P
open import Data.Product.Base using (_,_)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring
  using (_×_; ×-homo-1; ×-assocˡ; ×-assoc-*; ×-comm-*; ×-congʳ)

private
  scale : ∀ k {a b} → a ≤ b → (k × a) ≤ (k × b)
  scale zero le = ref refl
  scale (suc k) le = mono le (scale k le)

  increase : ∀ {a b} x → 0# ≤ x → a N.≤ b → (a × x) ≤ (b × x)
  increase {zero} {zero} x pos _ = ref refl
  increase {zero} {suc b} x pos _ = chain (ref (sym (+-identityˡ 0#)))
    (mono pos (increase x pos (z≤n {b})))
  increase x pos (s≤s le) = mono (ref refl) (increase x pos le)

  power-scale : ∀ k x n → (k × x) ^ n ≈ (k N.^ n) × (x ^ n)
  power-scale k x zero = sym (×-homo-1 1#)
  power-scale k x (suc n) = trans (*-cong refl (power-scale k x n))
    (trans (×-assoc-* k x ((k N.^ n) × (x ^ n)))
      (trans (×-congʳ k (×-comm-* (k N.^ n) x (x ^ n)))
        (×-assocˡ (x * (x ^ n)) k (k N.^ n))))

-- Apply the power test at one selected n for each k. The resulting
-- k·x ≤ (k+1)·y has fixed additive error y.
remove : Archimedean →
  (∀ a b n → 1 N.≤ n → (a ^ n) ≤ (b ^ n) → a ≤ b) →
  ∀ d h x y → (∀ n → 0# ≤ (y ^ n)) →
  (∀ n → (x ^ n) ≤ ((suc (n N.* h) N.^ d) × (y ^ n))) → x ≤ y
remove arch reflect d h x y pos bound = arch x y y step
  where
  step : ∀ k → (suc k × x) ≤ ((suc k × y) + y)
  step k with absorb d h k
  ... | n , positive , cost = chain (reflect (suc k × x) (suc (suc k) × y) n positive proof)
    (ref (+-comm y (suc k × y)))
    where
    a = suc k N.^ n
    b = suc (n N.* h) N.^ d
    proof : ((suc k × x) ^ n) ≤ ((suc (suc k) × y) ^ n)
    proof = chain (ref (power-scale (suc k) x n))
      (chain (scale a (bound n))
      (chain (ref (×-assocˡ (y ^ n) a b))
      (chain (increase (y ^ n) (pos n)
        (P.≤-trans (P.≤-reflexive (P.*-comm a b)) cost))
        (ref (sym (power-scale (suc (suc k)) y n))))))
