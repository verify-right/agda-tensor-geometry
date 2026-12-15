{-# OPTIONS --safe --without-K #-}
-- Symⁿ over the field F₂ = ({false, true}, xor, ∧): the binomial coefficient 2 vanishes.
--
-- Sym² [1 1; 0 1] over ℤ is Pascal's triangle with entry 2 in row 1, column 2; over F₂ that entry is 0.
-- The composition law `sym-comp` and the triangular determinant hold over every commutative ring, so also here.
module Arithmetic.SymmetricPowerCharTwoExample where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BP
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)

private
  R : CommutativeRing _ _
  R = BP.xor-∧-commutativeRing

open import Arithmetic.SymmetricPower (CommutativeRing.isCommutativeRing R)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Matrix.Determinant R using (det)

mk : Bool → Bool → Bool → Bool → Matrix 2 2
mk a b c d fz fz = a
mk a b c d fz (fs fz) = b
mk a b c d (fs fz) fz = c
mk a b c d (fs fz) (fs fz) = d

-- Over ℤ the entry (1, 2) of Sym² [1 1; 0 1] is 2 = 0 in F₂.
pascal-mod-2 : sym 2 (mk true true false true) (fs fz) (fs (fs fz)) ≡ false
pascal-mod-2 = refl

-- Sym² [1 1; 0 1] = [1 1 1; 0 1 0; 0 0 1] over F₂.
pascal-row : (sym 2 (mk true true false true) fz (fs fz) ≡ true) × (sym 2 (mk true true false true) fz (fs (fs fz)) ≡ true)
pascal-row = refl , refl

-- det A = 1 for A = [1 1; 1 0] (−1 = 1 in F₂), and det Sym³ A = 1^6 = 1.
det-sym-F₂ : det (sym 3 (mk true true true false)) ≡ true
det-sym-F₂ = refl
