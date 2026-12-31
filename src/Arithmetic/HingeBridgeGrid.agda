{-# OPTIONS --safe --without-K #-}
-- Integer values with nondecreasing increments as rational convex data.
--
-- Let F : ℕ → ℤ satisfy F (i+1) − F i ≤ F (i+2) − F (i+1) for i+1 < U. On
-- the nodes 0 , … , U the values ι ∘ F are `ConvexData` in the sense of
-- `Arithmetic.DiscreteConvexInterpolationRational` (agda-convex-geometry)
-- (`data`). Hence the piecewise-linear interpolant is convex on ℚ (`convex`)
-- and equals ι (F i) at every node i ≤ U (`at-node`).
-- `Geometric` applies this to the grid values F i = A^(i+1) B^(U−i) of
-- `Arithmetic.GeometricSupport.Grid`.
module Arithmetic.HingeBridgeGrid where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ↥_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Linked using (Linked; [-]; _∷_)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Arithmetic.RationalInclusion using (ι; ι-+)
open import Arithmetic.HingeBridgeCast using (ι-mono; ι-sub)
open import Arithmetic.HingeRepresentationRational using (SlopesUp)
open import Arithmetic.DiscreteConvexInterpolationRational
  using (Convex; ConvexData; sec; sec-spec; breaks; interp; interp-node; interp-convex)
open import Arithmetic.GeometricSupport using (module Grid)

node : ℕ → ℚ
node i = ι (+ i)

-- node k , … , node (k+n−1)
from : ℕ → ℕ → List ℚ
from k zero = []
from k (suc n) = node k ∷ from (suc k) n

private
  step< : ∀ k → node k ℚ.< node (suc k)
  step< k = subst₂ ℚ._<_ (Q.+-identityˡ (node k)) (sym (ι-+ (+ 1) (+ k)))
    (Q.+-monoˡ-< (node k) (Q.positive⁻¹ 1ℚ))

  width : ∀ k → node (suc k) ℚ.- node k ≡ 1ℚ
  width k = trans (cong (ℚ._- node k) (ι-+ (+ 1) (+ k))) (cancel (node k))
    where cancel : ∀ a → 1ℚ ℚ.+ a ℚ.- a ≡ 1ℚ
          cancel = solve-∀

nodes-increasing : ∀ k n → Linked ℚ._<_ (node k ∷ from (suc k) n)
nodes-increasing k zero = [-]
nodes-increasing k (suc n) = step< k ∷ nodes-increasing (suc k) n

node∈ : ∀ k n i → i ≤ₙ n → node (k ℕ.+ i) ∈ (node k ∷ from (suc k) n)
node∈ k n zero _ = here (cong node (N.+-identityʳ k))
node∈ k (suc n) (suc i) (s≤s h) =
  there (subst (λ j → node j ∈ from (suc k) (suc n)) (sym (N.+-suc k i)) (node∈ (suc k) n i h))

module Values (F : ℕ → ℤ) (U : ℕ)
  (bend : ∀ i → suc i <ₙ U → F (suc i) ℤ.- F i ℤ.≤ F (suc (suc i)) ℤ.- F (suc i)) where

  -- Only the values at the nodes matter.
  f : ℚ → ℚ
  f q = ι (F ℤ.∣ ↥ q ∣)

  secant : ∀ k → sec f (node k) (node (suc k)) ≡ ι (F (suc k) ℤ.- F k)
  secant k = trans (sym (Q.*-identityʳ _))
    (trans (cong (sec f (node k) (node (suc k)) ℚ.*_) (sym (width k)))
      (trans (sec-spec f (step< k)) (sym (ι-sub (F (suc k)) (F k)))))

  private
    up : ∀ k n → suc k ℕ.+ n ≤ₙ U →
      SlopesUp (sec f (node k) (node (suc k))) (breaks f (node (suc k)) (from (suc (suc k)) n))
    up k zero _ = tt
    up k (suc n) h =
      subst₂ ℚ._≤_ (sym (secant k)) (sym (secant (suc k))) (ι-mono (bend k
        (N.≤-trans (s≤s (s≤s (N.m≤m+n k n))) (N.≤-trans (N.≤-reflexive (cong suc (sym (N.+-suc k n)))) h)))) ,
      up (suc k) n (N.≤-trans (N.≤-reflexive (cong suc (sym (N.+-suc k n)))) h)

    data-upto : ∀ n → n ≤ₙ U → ConvexData f (node 0) (from 1 n)
    data-upto zero _ = tt
    data-upto (suc n) h = up 0 n h

  data-nodes : ConvexData f (node 0) (from 1 U)
  data-nodes = data-upto U N.≤-refl

  interpolant : ℚ → ℚ
  interpolant = interp f (node 0) (from 1 U)

  convex : Convex interpolant
  convex = interp-convex f (node 0) (from 1 U) (nodes-increasing 0 U) data-nodes

  at-node : ∀ i → i ≤ₙ U → interpolant (node i) ≡ ι (F i)
  at-node i h = interp-node f (node 0) (from 1 U) (nodes-increasing 0 U) (node i) (node∈ 0 U i h)

module Geometric (B d U : ℕ) where
  open Grid B d U using (F; s; step; monotone)

  bend : ∀ i → suc i <ₙ U → F (suc i) ℤ.- F i ℤ.≤ F (suc (suc i)) ℤ.- F (suc i)
  bend i h = subst₂ ℤ._≤_ (sym (step i (N.<⇒≤ h))) (sym (step (suc i) h))
    (monotone (suc i) (suc (suc i)) (N.n≤1+n (suc i)) h)

  open Values F U bend public using (data-nodes; interpolant; convex; at-node)
