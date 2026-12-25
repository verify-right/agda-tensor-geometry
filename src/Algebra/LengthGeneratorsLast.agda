{-# OPTIONS --safe --without-K #-}
-- Generators placed last do not change length.
-- For A : n × n with det A ≠ 0 and B′ : b × n, the matrix [A 0; B′ I] is equivalent to [A 0; 0 I]
-- by the column operation [I 0; −B′ I], so its pivot exponents sum to that of A.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthGeneratorsLast {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; -_; semiring; refl; sym; trans; +-cong; +-comm; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ; zeroʳ; zeroˡ; *-identityʳ; *-congˡ; *-congʳ)
open import Data.Nat.Base as ℕ using (ℕ; _<_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-identityˡ; ·-identityʳ; ·-cong; I)
open import Matrix.BlockCat semiring
open import Matrix.BlockDiagonal R using (bd-I)
open import Matrix.BlockTriangularDeterminant R using (ut)
open import Matrix.Determinant R using (det; det-identity)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (zero-·)
open import Matrix.Equivalence R using (Equivalent; Invertible; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate; invertible-I)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; valuation-one)
open import Algebra.SmithLocalExponents R using (vsum; exponent-cong)
open import Algebra.SmithDeterminantLength R E M using (det-valuation; det-nz)
open import Algebra.LengthAdditive R using (valuation-ut)
open import Algebra.DeterminantEquivalent R using (det-equivalent-assoc; valuation-equivalent)

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  neg : ∀ {m n} → Matrix m n → Matrix m n
  neg C i j = - C i j

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  ⊞-Zl : ∀ {m n} (X : Matrix m n) → (Zm ⊞ X) ≋ X
  ⊞-Zl X i j = +-identityˡ _

  ⊞-Zr : ∀ {m n} (X : Matrix m n) → (X ⊞ Zm) ≋ X
  ⊞-Zr X i j = +-identityʳ _

  nz-equiv : ∀ {n} {X Y : Matrix n n} → Equivalent X Y → ¬ (det X ≈ 0#) → ¬ (det Y ≈ 0#)
  nz-equiv e dx z = dx (trans (proj₂ (proj₂ (det-equivalent-assoc e)))
    (trans (*-congʳ z) (zeroˡ _)))

-- The lower unitriangular matrix [I 0; X I].
lt : ∀ {n b} → Matrix b n → Matrix (n ℕ.+ b) (n ℕ.+ b)
lt X = vcat (hcat I Zm) (hcat X I)

-- [Y Z] · [I 0; X I] = [Y + Z·X  Z]
row-lt : ∀ {m n b} (Y : Matrix m n) (Z : Matrix m b) (X : Matrix b n) →
  (hcat Y Z · lt X) ≋ hcat (Y ⊞ (Z · X)) Z
row-lt Y Z X = ≋-trans (hcat-vcat Y Z (hcat I Zm) (hcat X I))
  (≋-trans (⊞-cong (≋-trans (·-hcat Y I Zm) (hcat-cong (·-identityʳ Y) (zr Y)))
                   (≋-trans (·-hcat Z X I) (hcat-cong ≋-refl (·-identityʳ Z))))
    (≋-trans (hcat-⊞ Y (Z · X) Zm Z) (hcat-cong ≋-refl (⊞-Zl Z))))

lt-mul : ∀ {n b} (X X′ : Matrix b n) → (X ⊞ X′) ≋ Zm → (lt X · lt X′) ≋ I
lt-mul {n} {b} X X′ h = ≋-trans (vcat-· (hcat I Zm) (hcat X I) (lt X′))
  (≋-trans (vcat-cong (row-lt I Zm X′) (row-lt X I X′))
    (≋-trans (vcat-cong
        (hcat-cong (≋-trans (⊞-cong ≋-refl (zero-· X′)) (⊞-Zr I)) ≋-refl)
        (hcat-cong (≋-trans (⊞-cong {A = X} ≋-refl (·-identityˡ X′)) h) ≋-refl))
      (bd-I {n} {b})))

lt-invertible : ∀ {n b} (X : Matrix b n) → Invertible (lt X)
lt-invertible X = record
  { inverse = lt (neg X)
  ; left = lt-mul (neg X) X (λ i j → -‿inverseˡ _)
  ; right = lt-mul X (neg X) (λ i j → -‿inverseʳ _) }

h1 : ∀ {n b} → Matrix n n → Matrix b n → Matrix (n ℕ.+ b) (n ℕ.+ b)
h1 A B′ = vcat (hcat A Zm) (hcat B′ I)

h1-equivalent : ∀ {n b} (A : Matrix n n) (B′ : Matrix b n) → Equivalent (h1 A B′) (ut A Zm I)
h1-equivalent A B′ = record
  { left-factor = I ; right-factor = lt (neg B′)
  ; left-invertible = invertible-I ; right-invertible = lt-invertible (neg B′)
  ; certificate = ≋-trans (·-cong {B = lt (neg B′)} (·-identityˡ _) ≋-refl)
      (≋-trans (vcat-· (hcat A Zm) (hcat B′ I) (lt (neg B′)))
        (vcat-cong
          (≋-trans (row-lt A Zm (neg B′)) (hcat-cong (≋-trans (⊞-cong ≋-refl (zero-· (neg B′))) (⊞-Zr A)) ≋-refl))
          (≋-trans (row-lt B′ I (neg B′)) (hcat-cong (≋-trans (⊞-cong {A = B′} ≋-refl (·-identityˡ (neg B′))) (λ i j → -‿inverseʳ _)) ≋-refl)))) }

-- vsum([A 0; B′ I]) = vsum(A)
vsum-generators-last : (U : Uniformizer) {n b : ℕ} {A : Matrix n n} {B′ : Matrix b n}
  (rA : S.Result A) (nzA : ∀ i → i < n → ¬ (factor (S.Result.normal rA) i ≈ 0#))
  (rH : S.Result (h1 A B′)) (nzH : ∀ i → i < n ℕ.+ b → ¬ (factor (S.Result.normal rH) i ≈ 0#)) →
  vsum U (factor (S.Result.normal rH)) (n ℕ.+ b) nzH P.≡ vsum U (factor (S.Result.normal rA)) n nzA
vsum-generators-last U {n} {b} {A} {B′} rA nzA rH nzH =
  P.trans (P.sym (det-valuation U rH nzH))
    (P.trans (valuation-equivalent (h1-equivalent A B′) U (det-nz U rH nzH) dT≢0)
      (P.trans (valuation-ut U A Zm I a≢0 i≢0)
        (P.trans (P.cong (valuation U (det A) a≢0 ℕ.+_) (P.trans (exponent-cong U i≢0 1≢0 (det-identity b)) (valuation-one U 1≢0)))
          (P.trans (NP.+-identityʳ _) (det-valuation U rA nzA)))))
  where
  a≢0 = det-nz U rA nzA
  1≢0 : ¬ (1# ≈ 0#)
  1≢0 e = a≢0 (trans (sym (*-identityʳ _)) (trans (*-congˡ e) (zeroʳ _)))
  i≢0 : ¬ (det (I {b}) ≈ 0#)
  i≢0 z = 1≢0 (trans (sym (det-identity b)) z)
  dT≢0 : ¬ (det (ut A Zm I) ≈ 0#)
  dT≢0 = nz-equiv (h1-equivalent A B′) (det-nz U rH nzH)
