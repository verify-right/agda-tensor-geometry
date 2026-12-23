{-# OPTIONS --safe --without-K #-}
-- The direct sum of rectangular matrices and its equivalences.
--
-- dsum A B = [[A, 0], [0, B]] : (m + p) × (n + q) for A : m × n and B : p × q. With the block-diagonal factors of
-- `Matrix.BlockDiagonal` (square P, Q):
--   bd P Q · dsum A B ≋ dsum (P·A) (Q·B)      (`bd-dsum`)
--   dsum A B · bd P Q ≋ dsum (A·P) (B·Q)      (`dsum-bd`)
-- hence equivalent summands give equivalent direct sums (`dsum-equivalent`). `Matrix.BlockDiagonal.bd` is the case of
-- square blocks.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.DirectSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (_≈_; _+_; 0#; semiring; refl; sym; trans; +-cong; +-identityʳ; +-identityˡ; zeroʳ)
open import Matrix.Base semiring using (Matrix; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong)
open import Matrix.BlockCat semiring
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (zero-·)
open import Matrix.BlockDiagonal R using (bd; bd-vcat; bd-bd; bd-invertible)
open import Matrix.Equivalence R using (Equivalent; invertible-I; certificate)
open Equivalent
open import Data.Nat.Base as ℕ using (ℕ)

Zm : ∀ {m n} → Matrix m n
Zm _ _ = 0#

dsum : ∀ {m n p q} → Matrix m n → Matrix p q → Matrix (m ℕ.+ p) (n ℕ.+ q)
dsum {m} {n} {p} {q} A B = vcat (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B)

dsum-cong : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → A ≋ A′ → B ≋ B′ → dsum A B ≋ dsum A′ B′
dsum-cong {m} {n} {p} {q} {A} {A′} {B} {B′} e f = vcat-cong (hcat-cong e (≋-refl {A = Zm {m} {q}})) (hcat-cong (≋-refl {A = Zm {p} {n}}) f)

private
  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

bd-dsum : ∀ {m n p q} (P : Matrix m m) (Q : Matrix p p) (A : Matrix m n) (B : Matrix p q) →
  (bd P Q · dsum A B) ≋ dsum (P · A) (Q · B)
bd-dsum {m} {n} {p} {q} P Q A B = ≋-trans (bd-vcat P Q (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B))
  (vcat-cong (≋-trans (·-hcat P A Zm) (hcat-cong {A = P · A} {A′ = P · A} ≋-refl (zr P)))
             (≋-trans (·-hcat Q Zm B) (hcat-cong {B = Q · B} {B′ = Q · B} (zr Q) ≋-refl)))

dsum-bd : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) (P : Matrix n n) (Q : Matrix q q) →
  (dsum A B · bd P Q) ≋ dsum (A · P) (B · Q)
dsum-bd {m} {n} {p} {q} A B P Q = ≋-trans (vcat-· (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) (bd P Q)) (vcat-cong top bottom)
  where
  top : (hcat A (Zm {m} {q}) · bd P Q) ≋ hcat (A · P) (Zm {m} {q})
  top = ≋-trans (hcat-vcat A Zm (hcat P (Zm {n} {q})) (hcat (Zm {q} {n}) Q))
    (λ i j → trans (+-cong (hcat-eq i j) (zero-· (hcat (Zm {q} {n}) Q) i j)) (+-identityʳ _))
    where
    hcat-eq : (A · hcat P (Zm {n} {q})) ≋ hcat (A · P) (Zm {m} {q})
    hcat-eq = ≋-trans (·-hcat A P Zm) (hcat-cong {A = A · P} {A′ = A · P} ≋-refl (zr A))
  bottom : (hcat (Zm {p} {n}) B · bd P Q) ≋ hcat (Zm {p} {n}) (B · Q)
  bottom = ≋-trans (hcat-vcat Zm B (hcat P (Zm {n} {q})) (hcat (Zm {q} {n}) Q))
    (λ i j → trans (+-cong (zero-· (hcat P (Zm {n} {q})) i j) (hcat-eq i j)) (+-identityˡ _))
    where
    hcat-eq : (B · hcat (Zm {q} {n}) Q) ≋ hcat (Zm {p} {n}) (B · Q)
    hcat-eq = ≋-trans (·-hcat B Zm Q) (hcat-cong {B = B · Q} {B′ = B · Q} (zr B) ≋-refl)

dsum-equivalent : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → Equivalent A A′ → Equivalent B B′ →
  Equivalent (dsum A B) (dsum A′ B′)
dsum-equivalent {A = A} {A′} {B} {B′} ea eb = record
  { left-factor = U
  ; right-factor = V
  ; left-invertible = bd-invertible (left-invertible ea) (left-invertible eb)
  ; right-invertible = bd-invertible (right-invertible ea) (right-invertible eb)
  ; certificate = ≋-trans {A = (U · dsum A B) · V} {B = dsum (left-factor ea · A) (left-factor eb · B) · V} {C = dsum A′ B′}
      (·-cong {A = U · dsum A B} {A′ = dsum (left-factor ea · A) (left-factor eb · B)} {B = V} {B′ = V}
        (bd-dsum (left-factor ea) (left-factor eb) A B) (≋-refl {A = V}))
      (≋-trans {A = dsum (left-factor ea · A) (left-factor eb · B) · V}
        {B = dsum ((left-factor ea · A) · right-factor ea) ((left-factor eb · B) · right-factor eb)} {C = dsum A′ B′}
        (dsum-bd (left-factor ea · A) (left-factor eb · B) (right-factor ea) (right-factor eb))
        (dsum-cong (Equivalent.certificate ea) (Equivalent.certificate eb)))
  }
  where
  U = bd (left-factor ea) (left-factor eb)
  V = bd (right-factor ea) (right-factor eb)
