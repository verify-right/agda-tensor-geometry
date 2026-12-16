{-# OPTIONS --safe --without-K #-}
-- det Symⁿ A = (det A)^E(n), E(n) = n(n+1)/2, for every 2×2 matrix A over every commutative ring R.
-- The integer proof divides out a nonzero entry. Here the entry a is replaced by the regular element a + X of R[X]:
-- for A_X = A + X·e₁₁ over R[X] the identity holds by `Arithmetic.SymmetricPowerDeterminantRegular`, and the
-- constant-term homomorphism R[X] → R (`Arithmetic.PolynomialShift.ev0-hom`) maps A_X to A. Symⁿ
-- (`Arithmetic.SymmetricPowerHom.sym-hom`) and det (`Matrix.Determinant.Hom.det-hom`) commute with ring homomorphisms,
-- so the identity specialises. No decidable equality and no case split on the entries.
-- Counterpart of the integer statement `Arithmetic.SymmetricPowerDeterminant.det-sym` (the case R = ℤ).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SymmetricPowerDeterminantGeneral {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; polyRing; _≈ₚ_; cons-cong; ≈-refl; ≈-sym; *-cong; const)
import Polynomial.ListRing R as PL
open import Arithmetic.PolynomialShift R using (ev0; ev0-hom; ev0-*; regular-minus)
open import Polynomial.ListTaylor R using (minus)
import Arithmetic.SymmetricPowerDeterminantRegular polyRing as G
import Arithmetic.SymmetricPower polyRing as YP
import Arithmetic.SymmetricPower R as YR
import Arithmetic.SymmetricPowerTriangular R as TR
import Arithmetic.PolynomialBounds R as BR
import Arithmetic.PolynomialBounds polyRing as BP
import Arithmetic.SymmetricPowerHom polyRing R ev0 ev0-hom as H
import Matrix.Determinant polyRing as DP
import Matrix.Determinant R as DR
import Matrix.Determinant.Hom polyRing R ev0 ev0-hom as DH
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
import Matrix.Base (CommutativeRing.semiring polyRing) as MP
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using ([]; _∷_)
module PR = CommutativeRing polyRing
import Algebra.Properties.Group as GPM
module GP = GPM (CommutativeRing.+-group R)
open CommutativeRing R using (Carrier; _≈_; _*_; 0#; 1#; refl; sym; trans; -_; -‿cong)
  renaming (*-cong to *ᴿ-cong)

-- The matrix A + X·e₁₁ over R[X].
AX : Matrix 2 2 → MP.Matrix 2 2
AX A fz fz = A fz fz ∷ 1# ∷ []
AX A fz (fs fz) = const (A fz (fs fz))
AX A (fs fz) fz = const (A (fs fz) fz)
AX A (fs fz) (fs fz) = const (A (fs fz) (fs fz))

-- Its constant term is A.
AX-ev0 : ∀ A i j → ev0 (AX A i j) ≈ A i j
AX-ev0 A fz fz = refl
AX-ev0 A fz (fs fz) = refl
AX-ev0 A (fs fz) fz = refl
AX-ev0 A (fs fz) (fs fz) = refl

-- a + X = X − (−a) is regular.
regular-AX : ∀ A → G.Regular (AX A fz fz)
regular-AX A {x} {y} e = regular-minus (- A fz fz) (PR.trans (*-cong lin≈ ≈-refl) (PR.trans e (*-cong (≈-sym lin≈) ≈-refl)))
  where
  lin≈ : minus (- A fz fz) ≈ₚ AX A fz fz
  lin≈ = cons-cong (GP.⁻¹-involutive (A fz fz)) ≈-refl

pow-ev0 : ∀ x k → ev0 (x BP.^ k) ≈ ev0 x BR.^ k
pow-ev0 x zero = refl
pow-ev0 x (suc k) = trans (ev0-* x (x BP.^ k)) (*ᴿ-cong refl (pow-ev0 x k))

pow-cong : ∀ {x y} k → x ≈ y → x BR.^ k ≈ y BR.^ k
pow-cong zero e = refl
pow-cong (suc k) e = *ᴿ-cong e (pow-cong k e)

det-sym : ∀ n (A : Matrix 2 2) → DR.det (YR.sym n A) ≈ DR.det A BR.^ TR.E n
det-sym n A = trans (sym left) (trans (ev0-cong main) (trans (pow-ev0 (DP.det (AX A)) (TR.E n)) (pow-cong (TR.E n) right)))
  where
  ev0-cong : ∀ {p q} → p ≈ₚ q → ev0 p ≈ ev0 q
  ev0-cong e = PL.at e 0
  main : DP.det (YP.sym n (AX A)) ≈ₚ DP.det (AX A) BP.^ TR.E n
  main = G.det-sym-regular n (AX A) (regular-AX A)
  left : ev0 (DP.det (YP.sym n (AX A))) ≈ DR.det (YR.sym n A)
  left = trans (DH.det-hom (YP.sym n (AX A)))
    (DR.det-cong (λ i j → trans (H.sym-hom n (AX A) i j) (YR.sym-cong n (AX-ev0 A) i j)))
  right : ev0 (DP.det (AX A)) ≈ DR.det A
  right = trans (DH.det-hom (AX A)) (DR.det-cong (AX-ev0 A))
