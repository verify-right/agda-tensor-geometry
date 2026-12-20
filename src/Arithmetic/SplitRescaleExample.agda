{-# OPTIONS --safe --without-K #-}
-- d = 8, t = 4: rescale a 1×1 split and check both derived error terms scale by t.
module Arithmetic.SplitRescaleExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero)
open import Data.Integer.Base using (ℤ; +_; _*_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix)
open import Integer.TwoError using (Split; split)
open import Arithmetic.SplitRescale using (rescale; G-scale; L-scale)

open Split

-- Y₀ = 10, A₀ = 1, C₀ = 9: G = C₀ - A₀ = 8 = d, L = Y₀ - C₀ = 1.
Y₀ A₀ C₀ : Matrix 1 1
Y₀ _ _ = + 10
A₀ _ _ = + 1
C₀ _ _ = + 9

d : ℤ
d = + 8

d∣8 : d ∣ (C₀ zero zero - A₀ zero zero)
d∣8 = divides (+ 1) refl

P : Split d Y₀
P = split A₀ C₀ (λ _ _ → d∣8)

t : ℤ
t = + 4

P′ : Split (t * d) (λ i j → t * Y₀ i j)
P′ = rescale t P

-- t·d = 32, t·A₀ = 4, t·C₀ = 36.
_ : A P′ zero zero ≡ + 4
_ = refl

_ : C P′ zero zero ≡ + 36
_ = refl

-- G′ = 32 = t·G = 4·8, by computation.
_ : G P′ zero zero ≡ + 32
_ = refl

-- L′ = 4 = t·L = 4·1, by computation.
_ : L P′ zero zero ≡ + 4
_ = refl

-- The general scaling lemmas specialize to these computed values.
G-check : G P′ zero zero ≡ t * G P zero zero
G-check = G-scale t P zero zero

L-check : L P′ zero zero ≡ t * L P zero zero
L-check = L-scale t P zero zero
