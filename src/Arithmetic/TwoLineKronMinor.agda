{-# OPTIONS --safe --without-K #-}
-- Nonzero minors of the two-line lift V ⊗ P over ℤ.
--
-- For an integer matrix V (m × m′) and a 2 × 2 matrix P, the lift is the Kronecker product V ⊗ P, with
-- entries (V ⊗ P)(combine i k)(combine j l) = V i j · P k l (`Matrix.Kronecker`). The trivial frame is P = I₂.
-- Selecting the row index maps i ⊠ id and the column index maps j ⊠ id of an r-minor of V gives the
-- Kronecker product of that minor with P. By `Matrix.KroneckerMinor.det-minor-⊗`,
--     det (lift minor) = det(V_{I,J})² · det(P)^r.
-- Consequences, for the rank-2r claim of the two-line frame lift:
--   (a) `lift-minor-≢0`: a nonzero r-minor of V gives a nonzero 2r-minor of V ⊗ P whenever det P ≠ 0;
--       for P = I₂ this is the trivial frame.
--   (b) `inverse-⇒-det≢0`: an integer 2 × 2 column change P with an integer inverse Q (P · Q ≋ I) has
--       det P ≠ 0, so (a) applies to the lift of P.
-- Only ℤ is treated. No hypothesis beyond the two displayed ones is assumed.
module Arithmetic.TwoLineKronMinor where

open import Algebra.Bundles using (CommutativeRing)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as ZP
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; _≢_)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring ZP.+-*-commutativeRing) using (_^_)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; _≋_; I)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (_⊗_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong; det-identity)
open import Matrix.KroneckerMinor ZP.+-*-commutativeRing using (_⊠_; det-minor-⊗)

-- The identity index map Fin 2 → Fin 2, selecting both coordinates of a two-line block.
idF : Fin 2 → Fin 2
idF c = c

-- Size bookkeeping for the rank-2r form. With r = suc k, the selected rows i ⊠ id have domain
-- Fin (r ℕ.* 2), and r ℕ.* 2 = suc (suc (k ℕ.* 2)) definitionally. So the minor has size suc N′ with
-- N′ = suc (k ℕ.* 2), the parameter of `Arithmetic.PrimeGreedyProfile.Result` for rank 2r.
2r-size : ∀ k → suc k ℕ.* 2 ≡ suc (suc (k ℕ.* 2))
2r-size k = Eq.refl

------------------------------------------------------------------------
-- Powers of nonzero integers

pow-≢0 : ∀ (x : ℤ) → x ≢ + 0 → ∀ n → x ^ n ≢ + 0
pow-≢0 x x≢0 zero ()
pow-≢0 x x≢0 (suc n) eq with ZP.i*j≡0⇒i≡0∨j≡0 x eq
... | inj₁ x≡0 = x≢0 x≡0
... | inj₂ xⁿ≡0 = pow-≢0 x x≢0 n xⁿ≡0

------------------------------------------------------------------------
-- The determinant of a selected minor of V ⊗ P

lift-det : ∀ {m m′ r} (V : Matrix m m′) (P : Matrix 2 2) (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (λ x y → (V ⊗ P) ((i ⊠ idF) x) ((j ⊠ idF) y)) ≡ det (λ a b → V (i a) (j b)) ^ 2 * det P ^ r
lift-det V P i j = det-minor-⊗ V P i j idF idF

private
  product-≢0 : ∀ {d x y : ℤ} r → d ≡ x ^ 2 * y ^ r → x ≢ + 0 → y ≢ + 0 → d ≢ + 0
  product-≢0 {x = x} {y} r e xz yz dz =
    [ pow-≢0 x xz 2 , pow-≢0 y yz r ]′ (ZP.i*j≡0⇒i≡0∨j≡0 (x ^ 2) (Eq.trans (Eq.sym e) dz))

-- (a) A nonzero r-minor of V and det P ≠ 0 give a nonzero 2r-minor of V ⊗ P.
lift-minor-≢0 : ∀ {m m′ r} (V : Matrix m m′) (P : Matrix 2 2) (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  det (λ a b → V (i a) (j b)) ≢ + 0 → det P ≢ + 0 →
  det (λ x y → (V ⊗ P) ((i ⊠ idF) x) ((j ⊠ idF) y)) ≢ + 0
lift-minor-≢0 {r = r} V P i j vz pz = product-≢0 r (lift-det V P i j) vz pz

-- (b) An integer inverse Q of the column change P gives det P ≠ 0.
inverse-⇒-det≢0 : ∀ (P Q : Matrix 2 2) → (P · Q) ≋ I → det P ≢ + 0
inverse-⇒-det≢0 P Q PQ≋I pz = 1≢0 h
  where
  one≡ : det P * det Q ≡ + 1
  one≡ = Eq.trans (Eq.sym (det-mul P Q)) (Eq.trans (det-cong PQ≋I) (det-identity 2))
  h : + 1 ≡ + 0
  h = Eq.trans (Eq.sym one≡) (Eq.trans (Eq.cong (_* det Q) pz) (ZP.*-zeroˡ (det Q)))
  1≢0 : + 1 ≢ + 0
  1≢0 ()
