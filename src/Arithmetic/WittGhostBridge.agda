{-# OPTIONS --safe --without-K #-}
-- The ghost components of `Polynomial.Dwork` over ℤ (with σ = id) are those of `Arithmetic.GhostLift`:
--   Polynomial.Dwork.ghost m x ≡ Arithmetic.GhostLift.ghost (n+1) m x   for x : ℕ → ℤ.
-- This lets results proved for Witt polynomials (agda-polynomial-algebra) apply to the ghost map mod p^L.
module Arithmetic.WittGhostBridge where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Morphism.Construct.Identity as Id
import Arithmetic.GhostLift as GL
open import Finite.SumZ using (sumZ)
open import Arithmetic.DiagonalNecessity using (pw)

ℤR : CommutativeRing _ _
ℤR = ZP.+-*-commutativeRing

module _ (n : ℕ) where
  import Polynomial.Dwork ℤR n (λ x → x) (Id.isRingHomomorphism (CommutativeRing.rawRing ℤR) (CommutativeRing.refl ℤR)) as PD
  import Polynomial.GhostSum ℤR as GS
  open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring ℤR) using (_^_)
  open import Polynomial.GhostLift ℤR using (N)
  open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring ℤR) using (_×_)

  ^-zpow : ∀ x k → x ^ k ≡ GL.zpow x k
  ^-zpow x zero = refl
  ^-zpow x (suc k) = cong (x *_) (^-zpow x k)

  N-eq : ∀ k → k × ℤ.1ℤ ≡ + k
  N-eq zero = refl
  N-eq (suc k) = cong (λ t → + 1 + t) (N-eq k)

  N-pw : ∀ i → N n ^ i ≡ pw (suc n) i
  N-pw zero = refl
  N-pw (suc i) = trans (cong₂ _*_ (N-eq (suc n)) (N-pw i)) (sym (GL.pw-suc (suc n) i))

  sum-bridge : ∀ k f g → (∀ i → f i ≡ g i) → GS.∑ k f ≡ sumZ k g
  sum-bridge zero f g h = refl
  sum-bridge (suc k) f g h = cong₂ _+_ (sum-bridge k f g h) (h k)

  ghost-bridge : ∀ m x → PD.ghost m x ≡ GL.ghost (suc n) m x
  ghost-bridge m x = sum-bridge (suc m) _ _ (λ i → cong₂ _*_ (N-pw i) (^-zpow (x i) (suc n ℕ.^ (m ∸ i))))
