{-# OPTIONS --safe --without-K #-}
-- det Symⁿ A = (det A)^E(n) over ℤ, E(n) = 0 + 1 + … + n = n(n+1)/2.
--
-- Fraction-free elimination from the composition law `sym-comp`, the triangular determinants and
-- `det-mul`; no division and no localisation.
--   a ≠ 0 :  L = [1 0; −c a] has L·A = [a b; 0 Δ] with Δ = ad − bc.  L is lower and L·A upper triangular, so
--            det Symⁿ L = aᴱ, det Symⁿ(LA) = (aΔ)ᴱ, and Symⁿ(LA) = Symⁿ L · Symⁿ A gives
--            aᴱ · det Symⁿ A = aᴱ · Δᴱ. Cancel the non-zero integer aᴱ. The same step cancels a in a·Δ = a·det A.
--   a = 0, c ≠ 0 :  the shear U = [1 1; 0 1] has det U = det Symⁿ U = 1, and (U·A)₀₀ = a + c = c ≠ 0.
--   c = 0 :  A is upper triangular and `det-upper` applies.
-- Cancelling aᴱ uses that ℤ has no zero divisors (`Data.Integer.Properties.i*j≡0⇒i≡0∨j≡0`).
module Arithmetic.SymmetricPowerDeterminant where

open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
import Data.Fin.Base as Fin
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as Eq
open import Algebra.Bundles using (CommutativeRing)

private
  R : CommutativeRing _ _
  R = ZP.+-*-commutativeRing

open import Arithmetic.PolynomialBounds ZP.+-*-isCommutativeRing using (_^_)
open import Arithmetic.SymmetricPower ZP.+-*-isCommutativeRing renaming (sym to Sym)
open import Arithmetic.SymmetricPowerTriangular ZP.+-*-isCommutativeRing using (E; det-upper; det-lower; ^-*)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.Determinant.Triangular R using (upper; lower)
import Ring.IntegerSolver R as S

mk : ℤ → ℤ → ℤ → ℤ → Matrix 2 2
mk a b c d fz fz = a
mk a b c d fz (fs fz) = b
mk a b c d (fs fz) fz = c
mk a b c d (fs fz) (fs fz) = d

------------------------------------------------------------------------
-- No zero divisors.

nz-pow : ∀ {x} → x ≢ + 0 → ∀ k → x ^ k ≢ + 0
nz-pow nz zero ()
nz-pow {x} nz (suc k) e with ZP.i*j≡0⇒i≡0∨j≡0 x e
... | inj₁ x0 = nz x0
... | inj₂ p0 = nz-pow nz k p0

cancel : ∀ {x y z} → x ≢ + 0 → x ℤ.* y ≡ x ℤ.* z → y ≡ z
cancel {x} {y} {z} nz e = ZP.*-cancelˡ-≡ x y z {{ℤ.≢-nonZero nz}} e

one-pow : ∀ k → (+ 1) ^ k ≡ + 1
one-pow zero = refl
one-pow (suc k) = trans (cong ((+ 1) ℤ.*_) (one-pow k)) refl

------------------------------------------------------------------------
-- Case a ≠ 0.

private
  elim : ∀ {x a y z} → x ≡ a → x ℤ.* (y ℤ.* + 1) ≡ (+ 1 ℤ.* (a ℤ.* + 1)) ℤ.* z → a ℤ.* y ≡ a ℤ.* z
  elim {x} {a} {y} {z} refl h = trans (S.solve 2 (λ a y → a S.:* y S.:= a S.:* (y S.:* S.con (+ 1))) refl a y)
    (trans h (S.solve 2 (λ a z → (S.con (+ 1) S.:* (a S.:* S.con (+ 1))) S.:* z S.:= a S.:* z) refl a z))

det-sym-a≠0 : ∀ n (A : Matrix 2 2) → A fz fz ≢ + 0 → det (Sym n A) ≡ det A ^ E n
det-sym-a≠0 n A a≢0 = result
  where
  a = A fz fz
  b = A fz (fs fz)
  c = A (fs fz) fz
  d = A (fs fz) (fs fz)
  L : Matrix 2 2
  L = mk (+ 1) (+ 0) (ℤ.- c) a
  LA : Matrix 2 2
  LA = L · A

  LA00 : LA fz fz ≡ a
  LA00 = S.solve 2 (λ a c → S.con (+ 1) S.:* a S.:+ (S.con (+ 0) S.:* c S.:+ S.con (+ 0)) S.:= a) refl a c
  LA10 : LA (fs fz) fz ≡ + 0
  LA10 = S.solve 2 (λ a c → (S.:- c) S.:* a S.:+ (a S.:* c S.:+ S.con (+ 0)) S.:= S.con (+ 0)) refl a c

  -- det (L·A) computed two ways.
  dLA : det LA ≡ LA fz fz ℤ.* (LA (fs fz) (fs fz) ℤ.* + 1)
  dLA = upper LA tri
    where
    tri : ∀ i j → Fin._<_ j i → LA i j ≡ + 0
    tri fz j ()
    tri (fs fz) fz _ = LA10
    tri (fs fz) (fs fz) (s≤s ())
  dL : det L ≡ + 1 ℤ.* (a ℤ.* + 1)
  dL = lower L tri
    where
    tri : ∀ i j → Fin._<_ i j → L i j ≡ + 0
    tri fz fz ()
    tri fz (fs fz) _ = refl
    tri (fs fz) fz ()
    tri (fs fz) (fs fz) (s≤s ())
  mulL : det LA ≡ det L ℤ.* det A
  mulL = det-mul L A

  eqn : LA fz fz ℤ.* (LA (fs fz) (fs fz) ℤ.* + 1) ≡ (+ 1 ℤ.* (a ℤ.* + 1)) ℤ.* det A
  eqn = trans (Eq.sym dLA) (trans mulL (cong (ℤ._* det A) dL))

  Δ≡ : LA (fs fz) (fs fz) ≡ det A
  Δ≡ = cancel a≢0 (elim LA00 eqn)

  -- the same on Symⁿ.
  s1 : det (Sym n LA) ≡ (LA fz fz ℤ.* LA (fs fz) (fs fz)) ^ E n
  s1 = det-upper n LA LA10
  s2 : det (Sym n L) ≡ (+ 1 ℤ.* a) ^ E n
  s2 = det-lower n L refl
  s3 : det (Sym n LA) ≡ det (Sym n L) ℤ.* det (Sym n A)
  s3 = trans (det-cong (sym-comp n L A)) (det-mul (Sym n L) (Sym n A))

  s4 : a ^ E n ℤ.* det A ^ E n ≡ a ^ E n ℤ.* det (Sym n A)
  s4 = trans (Eq.sym (^-* a (det A) (E n)))
        (trans (cong (_^ E n) (cong₂ ℤ._*_ (Eq.sym LA00) (Eq.sym Δ≡)))
          (trans (Eq.sym s1)
            (trans s3 (cong (ℤ._* det (Sym n A)) (trans s2 (cong (_^ E n) (ZP.*-identityˡ a)))))))

  result : det (Sym n A) ≡ det A ^ E n
  result = Eq.sym (cancel (nz-pow a≢0 (E n)) s4)

------------------------------------------------------------------------
-- Case a = 0, c ≠ 0: shear, then the previous case.

det-sym-shear : ∀ n (A : Matrix 2 2) → A fz fz ≡ + 0 → A (fs fz) fz ≢ + 0 → det (Sym n A) ≡ det A ^ E n
det-sym-shear n A a0 c≢0 = result
  where
  U : Matrix 2 2
  U = mk (+ 1) (+ 1) (+ 0) (+ 1)
  UA : Matrix 2 2
  UA = U · A
  UA00 : UA fz fz ≡ A (fs fz) fz
  UA00 = trans (S.solve 2 (λ a c → S.con (+ 1) S.:* a S.:+ (S.con (+ 1) S.:* c S.:+ S.con (+ 0)) S.:= a S.:+ c) refl (A fz fz) (A (fs fz) fz))
    (trans (cong (ℤ._+ A (fs fz) fz) a0) (ZP.+-identityˡ _))
  nz : UA fz fz ≢ + 0
  nz e = c≢0 (trans (Eq.sym UA00) e)

  dU : det U ≡ + 1 ℤ.* (+ 1 ℤ.* + 1)
  dU = upper U tri
    where
    tri : ∀ i j → Fin._<_ j i → U i j ≡ + 0
    tri fz j ()
    tri (fs fz) fz _ = refl
    tri (fs fz) (fs fz) (s≤s ())
  dUA : det UA ≡ det A
  dUA = trans (det-mul U A) (trans (cong (ℤ._* det A) dU) (ZP.*-identityˡ (det A)))
  sU : det (Sym n U) ≡ + 1
  sU = trans (det-upper n U refl) (trans (cong (_^ E n) (ZP.*-identityˡ (+ 1))) (one-pow (E n)))
  t1 : det (Sym n UA) ≡ det (Sym n A)
  t1 = trans (det-cong (sym-comp n U A)) (trans (det-mul (Sym n U) (Sym n A))
         (trans (cong (ℤ._* det (Sym n A)) sU) (ZP.*-identityˡ _)))
  result : det (Sym n A) ≡ det A ^ E n
  result = trans (Eq.sym t1) (trans (det-sym-a≠0 n UA nz) (cong (_^ E n) dUA))

------------------------------------------------------------------------
-- Case c = 0 and the theorem.

det-sym-upper : ∀ n (A : Matrix 2 2) → A (fs fz) fz ≡ + 0 → det (Sym n A) ≡ det A ^ E n
det-sym-upper n A c0 = trans (det-upper n A c0) (cong (_^ E n) (Eq.sym (trans (upper A tri) (S.solve 2 (λ a d → a S.:* (d S.:* S.con (+ 1)) S.:= a S.:* d) refl (A fz fz) (A (fs fz) (fs fz))))))
  where
  tri : ∀ i j → Fin._<_ j i → A i j ≡ + 0
  tri fz j ()
  tri (fs fz) fz _ = c0
  tri (fs fz) (fs fz) (s≤s ())

-- det Symⁿ A = (det A)^(0 + 1 + … + n).
det-sym : ∀ n (A : Matrix 2 2) → det (Sym n A) ≡ det A ^ E n
det-sym n A with A (fs fz) fz ZP.≟ + 0
... | yes c0 = det-sym-upper n A c0
... | no c≢0 with A fz fz ZP.≟ + 0
...   | yes a0 = det-sym-shear n A a0 c≢0
...   | no a≢0 = det-sym-a≠0 n A a≢0
