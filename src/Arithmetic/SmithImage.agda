{-# OPTIONS --safe --without-K #-}
-- Image size modulo p^k of any rectangular integer matrix.
open import Data.Nat.Base using (ℕ; suc; _^_; _∸_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithImage (q : ℕ) (prime : Prime (suc (suc q))) where

open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (sym; subst; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import NumberTheory.Valuation q using (p; factorize; exponent)
open import Arithmetic.PrimePowerImage q prime using (period)
open import Arithmetic.Profile using (excess; cum; excess-suc)
import Arithmetic.MatrixImage as M

-- Only nonzero pivots contribute. Free input coordinates leave the output unchanged.
valuations : ∀ {m n} {D : Matrix m n} → Smith D → List ℕ
valuations (no-rows _) = []
valuations (no-cols _) = []
valuations (zeros _ _) = []
valuations (pivot d D e dv t) = exponent (factorize (suc d)) ∷ valuations t

module _ (k : ℕ) where
  open M (+ (p ^ k))

  diagonal-count : ∀ {m n} {D : Matrix m n} (s : Smith D) →
    Count D (p ^ excess (valuations s) k)
  diagonal-count (no-rows D) = zero-count λ ()
  diagonal-count (no-cols D) = zero-count λ i ()
  diagonal-count (zeros D z) = zero-count z
  diagonal-count {D = A} (pivot d D e dv s) =
    subst (Count A) (sym (N.^-distribˡ-+-* p a (excess (valuations s) k)))
      (pivot-count {h = p ^ a} {{N.m^n≢0 p a}} (+ suc d) D e
        (period (+ suc d) F k) (diagonal-count s))
    where
    F = factorize (suc d)
    a = k ∸ exponent F

  image-count : ∀ {m n} {A : Matrix m n} (r : Result A) →
    Count A (p ^ excess (valuations (Result.normal r)) k)
  image-count r = transport (Result.equivalent r) (diagonal-count (Result.normal r))

  smith-image : ∀ {m n} (A : Matrix m n) →
    Count A (p ^ excess (valuations (Result.normal (smith A))) k)
  smith-image A = image-count (smith A)

-- Each pivot of valuation below k+1 contributes a factor p to the growth.
precision-step : ∀ {m n} {A : Matrix m n} (r : Result A) k →
  let a = valuations (Result.normal r) in
  M.Count (+ (p ^ suc k)) A ((p ^ excess a k) Data.Nat.Base.* (p ^ cum a (suc k)))
precision-step {A = A} r k =
  subst (M.Count (+ (p ^ suc k)) A)
    (trans (cong (p ^_) (excess-suc a k)) (N.^-distribˡ-+-* p (excess a k) (cum a (suc k))))
    (image-count (suc k) r)
  where
  a = valuations (Result.normal r)
