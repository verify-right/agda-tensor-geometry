{-# OPTIONS --safe --without-K #-}
-- Integer coefficient sequences of the fermionic contraction kernel.
--
-- After setting z = 1 and w = X, contracting a creation field with an
-- annihilation field gives a power of (1 - X)⁻¹. Its expansion at zero has
-- coefficient sequence F k : ℤ → ℤ,
--
--   F (k + 1) s = C(k + s, k)  for s ≥ 0, and 0 for s < 0,
--   F 0 s       = δ(s, 0),
--
-- and its expansion at infinity has coefficient sequence
--
--   R k s = (-1)^k · F k (-s - k).
--
-- Multiplication by 1 - X acts on coefficient sequences as the backward
-- difference Δ f s = f s - f (s - 1). It lowers k by one (`difference`).
--
-- Source: constructive counterpart of `forwardKernel`, `reverseKernel` and
-- `difference_forwardKernel` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickKernel.lean
-- The Lean file defines F through the power series (1 - X)^(-k); here F is
-- defined directly by binomial coefficients (the Lean lemma
-- `forwardKernel_succ_nat`), so the difference law is Pascal's rule.
module Arithmetic.FermionKernel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
open import Data.Integer.Properties using (pos-+)
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≗_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Probability.FixedWeight using (choose; choose-above)

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

------------------------------------------------------------------------
-- The two expansions

F : ℕ → ℤ → ℤ
F zero    (+ zero)   = 1ℤ
F zero    (+ suc _)  = 0ℤ
F zero    -[1+ _ ]   = 0ℤ
F (suc k) (+ n)      = + choose (n ℕ.+ k) k
F (suc k) -[1+ _ ]   = 0ℤ

R : ℕ → ℤ → ℤ
R k s = -1ℤ ^ k * F k (- s - + k)

------------------------------------------------------------------------
-- The forward difference law is Pascal's rule

private
  -- Subtracting a natural summand inside ℤ.
  cancel : ∀ a b → + (a ℕ.+ b) - + b ≡ + a
  cancel a b = trans (cong (_- + b) (pos-+ a b))
    (solve 2 (λ x y → (x :+ y) :- y := x) refl (+ a) (+ b))

difference : ∀ k s → F (suc k) s - F (suc k) (s - 1ℤ) ≡ F k s
difference zero    (+ zero)    = refl
difference zero    (+ suc n)   = refl
difference zero    -[1+ n ]    = refl
difference (suc k) (+ zero)    = cong +_ (trans (ℕP.+-identityʳ _)
  (trans (cong (choose k k ℕ.+_) (choose-above k (suc k) (ℕP.n<1+n k))) (ℕP.+-identityʳ _)))
difference (suc k) (+ suc n)   =
  trans (cancel (choose (n ℕ.+ suc k) k) (choose (n ℕ.+ suc k) (suc k)))
        (cong (λ m → + choose m k) (ℕP.+-suc n k))
difference (suc k) -[1+ n ]    = refl
