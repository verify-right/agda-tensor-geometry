{-# OPTIONS --safe --without-K #-}
-- BC-7: the Gram adjugate projector over a commutative ring.
--
-- For B : n × r, G = BᵀB (r × r), d = det G and Q = B · adj G · Bᵀ (n × n):
--   gram-adj      : G · adj G ≋ d ⋆ I          (adjugate identity for G)
--   Q-quadratic   : Q · Q ≋ d ⋆ Q              (Q is d times an idempotent)
-- No division is used; d is not assumed invertible. Over a field with d ≠ 0,
-- Q/d is the orthogonal projector onto the column space of B.
-- Remaining for BC-8 (need adj G · G = d I, i.e. adj Gᵀ = (adj G)ᵀ, and an
-- ordered ring for d > 0): Qᵀ ≋ Q, Q · B ≋ d ⋆ B, A·B = 0 → A·Q = 0.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., CUP 2013,
--   §0.8.2 (adjugate identity) and §7.3 (orthogonal projector B(BᵀB)⁻¹Bᵀ).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.GramProjector {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
open import Matrix.Determinant R using (det)
open import Matrix.Adjugate R using (adj; adjugate-diagonal; adjugate-off)

private
  variable m k n r : ℕ

------------------------------------------------------------------------
-- Scalar multiplication.

infixr 7 _⋆_
_⋆_ : Carrier → Matrix m n → Matrix m n
(s ⋆ A) i j = s * A i j

⋆-cong : ∀ {s s′} {A A′ : Matrix m n} → s ≈ s′ → A ≋ A′ → s ⋆ A ≋ s′ ⋆ A′
⋆-cong e f i j = *-cong e (f i j)

·-⋆ˡ : (s : Carrier) (A : Matrix m k) (B : Matrix k n) → A · (s ⋆ B) ≋ s ⋆ (A · B)
·-⋆ˡ {k = k} s A B i j = trans (sum-cong-≋ {k} (λ l → lemma (A i l) s (B l j)))
  (sym (*-distribˡ-sum {k} s (λ l → A i l * B l j)))
  where
  lemma : ∀ a s b → a * (s * b) ≈ s * (a * b)
  lemma a s b = trans (sym (*-assoc a s b)) (trans (*-congʳ (*-comm a s)) (*-assoc s a b))

·-⋆ʳ : (s : Carrier) (A : Matrix m k) (B : Matrix k n) → (s ⋆ A) · B ≋ s ⋆ (A · B)
·-⋆ʳ {k = k} s A B i j = trans (sum-cong-≋ {k} (λ l → *-assoc s (A i l) (B l j)))
  (sym (*-distribˡ-sum {k} s (λ l → A i l * B l j)))

-- The scalar matrix s ⋆ I acts as multiplication by s.
scalar-left : (s : Carrier) (A : Matrix m n) → (s ⋆ I) · A ≋ s ⋆ A
scalar-left s A = ≋-trans (·-⋆ʳ s I A) (⋆-cong refl (·-identityˡ A))

------------------------------------------------------------------------
-- The Gram matrix, its determinant and the projector.

gram : Matrix n r → Matrix r r
gram B = (B ᵀ) · B

gram-det : Matrix n r → Carrier
gram-det B = det (gram B)

projector : Matrix n r → Matrix n n
projector B = (B · adj (gram B)) · (B ᵀ)

-- G · adj G = (det G) ⋆ I, from the diagonal and off-diagonal adjugate identities.
adjugate-identity : (A : Matrix r r) → A · adj A ≋ det A ⋆ I
adjugate-identity A i j with i ≟ j
... | yes P.refl = trans (adjugate-diagonal A i) (sym (trans (*-congˡ (reflexive (I-diag i))) (*-identityʳ _)))
  where
  I-diag : ∀ {n} (i : Fin n) → I i i P.≡ 1#
  I-diag Fin.zero = P.refl
  I-diag (Fin.suc i) = I-diag i
... | no i≢j = trans (adjugate-off A i j i≢j) (sym (trans (*-congˡ (reflexive (I-off i≢j))) (zeroʳ _)))
  where
  I-off : ∀ {n} {i j : Fin n} → i P.≢ j → I i j P.≡ 0#
  I-off {i = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
  I-off {i = Fin.zero} {Fin.suc j} ne = P.refl
  I-off {i = Fin.suc i} {Fin.zero} ne = P.refl
  I-off {i = Fin.suc i} {Fin.suc j} ne = I-off (λ e → ne (P.cong Fin.suc e))

gram-adj : (B : Matrix n r) → gram B · adj (gram B) ≋ gram-det B ⋆ I
gram-adj B = adjugate-identity (gram B)

-- Q² = d Q.
projector-quadratic : (B : Matrix n r) → projector B · projector B ≋ gram-det B ⋆ projector B
projector-quadratic {n} {r} B = ≋-trans (·-assoc P Bᵀ (P · Bᵀ)) (≋-trans (·-cong {A = P} ≋-refl step) (·-⋆ˡ d P Bᵀ))
  where
  d = gram-det B
  Bᵀ = B ᵀ
  P = B · adj (gram B)
  -- Bᵀ · (P · Bᵀ) = d ⋆ Bᵀ
  step : Bᵀ · (P · Bᵀ) ≋ d ⋆ Bᵀ
  step = ≋-trans (≋-sym (·-assoc Bᵀ P Bᵀ)) (≋-trans (·-cong {B = Bᵀ} (≋-sym (·-assoc Bᵀ B (adj (gram B)))) ≋-refl)
         (≋-trans (·-cong {B = Bᵀ} (gram-adj B) ≋-refl) (scalar-left d Bᵀ)))
