{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)

-- From the fermion Pascal inverse to a left inverse of the pairing matrix.
--
-- Enumerate the labels of the downset of energy ≤ H as e : Fin m → Word n d
-- (`Arithmetic.LabelEnumeration`) and let
--   C i j = fromℤ (pairing (e i) (e j)),   B i j = fromℤ (pairing⁻¹ H (e i) (e j)).
-- `FermionPascal.left-inverse` becomes B · C ≋ I, so a crossing paired by C
-- is turned into `Works` by the row map B (`Arithmetic.CrossingInverse.invert`).
-- The hypothesis `Paired C f g` is the state-level crossing identity; it is not
-- proved here.
module Arithmetic.CrossingBridge {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Arithmetic.FermionPascal using (energy; pairing; pairing⁻¹; left-inverse)
import Arithmetic.IntegerTransport as IT
import Arithmetic.LabelEnumeration as LE
import Matrix.Base as MB
open import Matrix.Compound using (Word)
CS : CommutativeSemiring _ _
CS = CommutativeRing.commutativeSemiring R

open import Arithmetic.Crossing CS using (Cut; Works)
open import Arithmetic.CrossingRowMap CS using (row)

private
  ℤR : CommutativeRing _ _
  ℤR = ZP.+-*-commutativeRing

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; setoid; sym; trans; refl; +-cong; +-identityʳ; semiring)
open IT R using (fromℤ; fromℤ-+; fromℤ-*)
open MB semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋)
private module Z = MB (CommutativeRing.semiring ℤR)
open import Relation.Binary.Reasoning.Setoid setoid
open import Arithmetic.CrossingInverse CS using (Paired; invert)

reflℤ : ∀ {x y} → x ≡ y → x ≈ y
reflℤ P.refl = refl

fromℤ-0 : fromℤ 0ℤ ≈ 0#
fromℤ-0 = refl

fromℤ-1 : fromℤ 1ℤ ≈ 1#
fromℤ-1 = +-identityʳ 1#

-- `fromℤ` carries sums over Fin k to sums.
fromℤ-sum : ∀ k (F : Fin k → ℤ) → fromℤ (Z.sum F) ≈ sum (λ i → fromℤ (F i))
fromℤ-sum zero F = fromℤ-0
fromℤ-sum (suc k) F = trans (fromℤ-+ (F zero) (Z.sum (λ i → F (suc i))))
  (+-cong refl (fromℤ-sum k (λ i → F (suc i))))

-- `fromℤ` carries the identity matrix to the identity matrix.
fromℤ-I : ∀ {k} (i j : Fin k) → fromℤ (Z.I i j) ≈ I i j
fromℤ-I zero zero = fromℤ-1
fromℤ-I zero (suc j) = fromℤ-0
fromℤ-I (suc i) zero = fromℤ-0
fromℤ-I (suc i) (suc j) = fromℤ-I i j

module _ {n d : ℕ} (H : ℕ) where
  private module E = LE.Enumeration ℤR {n} {d} energy H

  C : Matrix E.size E.size
  C i j = fromℤ (pairing (E.e i) (E.e j))

  B : Matrix E.size E.size
  B i j = fromℤ (pairing⁻¹ H (E.e i) (E.e j))

  -- The Pascal inverse over the enumerated labels is a left inverse.
  left : B · C ≋ I
  left i j = begin
    sum (λ k → B i k * C k j)
      ≈⟨ sum-cong-≋ {E.size} (λ k → sym (fromℤ-* (pairing⁻¹ H (E.e i) (E.e k)) (pairing (E.e k) (E.e j)))) ⟩
    sum (λ k → fromℤ (pairing⁻¹ H (E.e i) (E.e k) ℤ.* pairing (E.e k) (E.e j)))
      ≈⟨ sym (fromℤ-sum E.size (λ k → pairing⁻¹ H (E.e i) (E.e k) ℤ.* pairing (E.e k) (E.e j))) ⟩
    fromℤ (Z.sum (λ k → pairing⁻¹ H (E.e i) (E.e k) ℤ.* pairing (E.e k) (E.e j)))
      ≈⟨ reflℤ (P.cong fromℤ (P.trans (P.sym (E.Σ≤-enumerate (λ M → pairing⁻¹ H (E.e i) M ℤ.* pairing M (E.e j)))) (P.trans (left-inverse H (E.e i) (E.e j) (E.e-label i) (E.e-label j)) (E.δ-e-I i j)))) ⟩
    fromℤ (Z.I i j)
      ≈⟨ fromℤ-I i j ⟩
    I i j ∎

  -- A crossing paired by the fermion pairing matrix C gives a crossing of the
  -- row-mapped cuts with the identity pairing.
  crossing : ∀ {r s k} (f : Cut E.size k r) (g : Cut E.size k s) →
    Paired C f g → Works (row B f) (row B g)
  crossing = invert B C left
