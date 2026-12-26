{-# OPTIONS --safe --without-K #-}

-- The coordinate form over ℚ of integer word functions is the integer form.
--
-- For x, y : Word a d → ℤ let ιx be the pointwise image under the ring
-- embedding ι : ℤ → ℚ (`Arithmetic.IntegerRational`).  Then
--
--     ⟨ιx, ιy⟩_ℚ = ι ⟨x, y⟩_ℤ                      (`pair-cast`),
--
-- because ι commutes with products (pointwise) and with the sum over words
-- (`Matrix.Determinant.Hom.box-hom`).  Since ι is injective, ⟨ιx, ιy⟩_ℚ = 0
-- exactly when ⟨x, y⟩_ℤ = 0 (`pair-zero`).  Also ι(n) = n·1 for n : ℕ
-- (`ι-nat`), which turns a positive integer determinant into the
-- hypothesis of `Algebra.RankOneIrreducible.irreducible-char0`.

open import Data.Nat.Base as ℕ using (ℕ)

module Tensor.WordFormIntegerCast (a d : ℕ) where

open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring QP.+-*-commutativeRing) using (_×_)
open import Arithmetic.IntegerRational using (ι; isRingHomomorphism; injective; +-homo; *-homo)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism using (box-hom)
open import Tensor.WordBasis using (Word; inner)
import Algebra.WordForm QP.+-*-commutativeRing a d as Q
import Matrix.Determinant QP.+-*-commutativeRing as DQ

-- Pointwise image of an integer word function.
cast : (Word a d → ℤ) → Word a d → ℚ
cast x w = ι (x w)

pair-cast : ∀ x y → Q.wordPair (cast x) (cast y) ≡ ι (inner x y)
pair-cast x y = trans
  (DQ.box-cong {d = d} (λ w → sym (*-homo (x w) (y w))))
  (sym (box-hom {m = a} {d = d} (λ w → x w ZB.* y w)))

ι-zero : ι (+ 0) ≡ 0ℚ
ι-zero = refl

pair-zero : ∀ x y → Q.wordPair (cast x) (cast y) ≡ 0ℚ → inner x y ≡ + 0
pair-zero x y e = injective (trans (sym (pair-cast x y)) e)

ι-nat : ∀ n → ι (+ n) ≡ n × ℚ.1ℚ
ι-nat ℕ.zero = refl
ι-nat (ℕ.suc n) = trans (+-homo (+ 1) (+ n)) (cong (ℚ._+_ ℚ.1ℚ) (ι-nat n))
