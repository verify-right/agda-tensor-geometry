{-# OPTIONS --safe --without-K #-}
-- `Stuhler.CovolumeTransfer.supermodular-ℕ` in ℤ³ ⊂ ℚ³, for the data of `Stuhler.InequalityExample`:
--   w = (1,1,0) spans U ∩ V, u = (0,1,1), v = (1,0,1); (w,u,v) = M·b′ with b′ the standard basis
--   (the saturation of U+V is ℤ³) and M the matrix with rows w, u, v, det M = 2, so (det M)² = 4 = 1 + 3.
--   Gram values: G(w) = 2, G(w,u) = G(w,v) = 3, G(b′) = 1.   Conclusion: 1·2 ≤ 3·3.
-- Equality of the families holds coordinatewise by `refl`; as vectors it needs function extensionality,
-- taken as the parameter `fext` (no postulate).
import Level
open import Axiom.Extensionality.Propositional using (Extensionality)
module Stuhler.CovolumeTransferExample
  (fext : Extensionality Level.zero Level.zero) where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix)
open import Stuhler.Shrink {3} using (V)
open import Stuhler.Inequality {3} using (G) renaming (ext to cat)
open import Stuhler.CovolumeTransfer {3} using (supermodular-ℕ; ι)
open import Stuhler.Rational using (division; dot)
open import Lattice.GramTransform +-*-commutativeRing division (dot 3) using (comb)
open import Stuhler.InequalityExample using (vec; w; u; v)

b′ : Fin 3 → V
b′ i = vec (e i fz) (e i (fs fz)) (e i (fs (fs fz)))
  where
  e : Fin 3 → Fin 3 → ℚ
  e fz fz = 1ℚ
  e (fs fz) (fs fz) = 1ℚ
  e (fs (fs fz)) (fs (fs fz)) = 1ℚ
  e _ _ = 0ℚ

-- Rows w, u, v.  The order of `cat (cat w u) v` is w, u, v.
M : Matrix 3 3
M fz j = w fz j
M (fs fz) j = u fz j
M (fs (fs fz)) j = v fz j

fam : ∀ i → cat (cat w u) v i ≡ comb M b′ i
fam i = fext (λ l → coord i l)
  where
  coord : ∀ i l → cat (cat w u) v i l ≡ comb M b′ i l
  coord fz fz = refl
  coord fz (fs fz) = refl
  coord fz (fs (fs fz)) = refl
  coord (fs fz) fz = refl
  coord (fs fz) (fs fz) = refl
  coord (fs fz) (fs (fs fz)) = refl
  coord (fs (fs fz)) fz = refl
  coord (fs (fs fz)) (fs fz) = refl
  coord (fs (fs fz)) (fs (fs fz)) = refl

result : 1 ℕ.* 2 ≤ 3 ℕ.* 3
result = supermodular-ℕ w u v b′ M 3 fam refl 2 3 3 1 refl refl refl refl
