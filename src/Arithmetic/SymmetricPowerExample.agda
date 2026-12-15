{-# OPTIONS --safe --without-K #-}
-- Symⁿ examples over ℤ: Pascal's triangle, Sym¹ A = A, and det Symⁿ A = (det A)^(n(n+1)/2) for A = [1 2; 3 4], n = 2, 3.
module Arithmetic.SymmetricPowerExample where

open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.SymmetricPower ZP.+-*-isCommutativeRing

A : Matrix 2 2
A fz fz = + 1
A fz (fs fz) = + 2
A (fs fz) fz = + 3
A (fs fz) (fs fz) = + 4

U : Matrix 2 2
U fz fz = + 1
U fz (fs fz) = + 1
U (fs fz) fz = + 0
U (fs fz) (fs fz) = + 1

-- Sym¹ A = A.
sym¹ : ∀ i j → sym 1 A i j ≡ A i j
sym¹ fz fz = refl
sym¹ fz (fs fz) = refl
sym¹ (fs fz) fz = refl
sym¹ (fs fz) (fs fz) = refl

-- Sym² [1 1; 0 1] is the upper triangular Pascal matrix [1 1 1; 0 1 2; 0 0 1].
pascal₂ : (sym 2 U fz (fs fz) ≡ + 1) × (sym 2 U fz (fs (fs fz)) ≡ + 1) × (sym 2 U (fs fz) (fs (fs fz)) ≡ + 2)
  × (sym 2 U (fs (fs fz)) (fs fz) ≡ + 0)
pascal₂ = refl , refl , refl , refl

-- det A = −2, so det Sym² A = (−2)³ = −8 and det Sym³ A = (−2)⁶ = 64.
det-A : det A ≡ -[1+ 1 ]
det-A = refl

det-sym² : det (sym 2 A) ≡ -[1+ 7 ]
det-sym² = refl

det-sym³ : det (sym 3 A) ≡ + 64
det-sym³ = refl

------------------------------------------------------------------------
-- The determinant theorem `det-sym : det (sym n A) ≡ (det A)^E(n)`, E(n) = 0 + 1 + … + n, in particular cases.

open import Arithmetic.SymmetricPowerDeterminant using (mk; det-sym)
open import Arithmetic.PolynomialBounds ZP.+-*-isCommutativeRing using (_^_)
open import Arithmetic.SymmetricPowerTriangular ZP.+-*-isCommutativeRing using (E)

-- Instance of the theorem: det Sym³ A = (−2)^E(3) = (−2)⁶.
theorem³ : det (sym 3 A) ≡ det A ^ E 3
theorem³ = det-sym 3 A

-- n = 0: Sym⁰ A = [1].
det-sym⁰ : det (sym 0 A) ≡ + 1
det-sym⁰ = refl

-- A singular matrix [1 2; 2 4]: det Sym² = 0.
det-sym-singular : det (sym 2 (mk (+ 1) (+ 2) (+ 2) (+ 4))) ≡ + 0
det-sym-singular = refl

-- A zero pivot with c ≠ 0, P = [0 1; 1 0]: det P = −1, det Sym³ P = (−1)⁶ = 1.
det-sym-pivot : det (sym 3 (mk (+ 0) (+ 1) (+ 1) (+ 0))) ≡ + 1
det-sym-pivot = refl

-- Both triangular orientations: det = (a d)^E(n) = 6⁶ = 46656 for n = 3.
det-sym-upper : det (sym 3 (mk (+ 2) (+ 7) (+ 0) (+ 3))) ≡ + 46656
det-sym-upper = refl

det-sym-lower : det (sym 3 (mk (+ 2) (+ 0) (+ 5) (+ 3))) ≡ + 46656
det-sym-lower = refl

-- Divisibility of entries (`Arithmetic.SymmetricPowerDivisibility`). For B = [1 6; 3 2]: 2 ∣ b gives 2^(j∸i) ∣ entry (i, j),
-- 3 ∣ c gives 3^(i∸j) ∣ entry (i, j).
open import Arithmetic.SymmetricPowerDivisibility ZP.+-*-isCommutativeRing using (divides; Dv; entry-div-b; entry-div-c)

B : Matrix 2 2
B = mk (+ 1) (+ 6) (+ 3) (+ 2)

-- The corner entry of Sym³ B is b³ = 216 = 27 · 2³.
corner-b : Dv (+ 2) 3 (sym 3 B fz (fs (fs (fs fz))))
corner-b = entry-div-b 3 B (divides (+ 3) refl) fz (fs (fs (fs fz)))

-- The opposite corner is c³ = 27 = 1 · 3³.
corner-c : Dv (+ 3) 3 (sym 3 B (fs (fs (fs fz))) fz)
corner-c = entry-div-c 3 B (divides (+ 1) refl) (fs (fs (fs fz))) fz
