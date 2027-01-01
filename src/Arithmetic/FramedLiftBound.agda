{-# OPTIONS --safe --without-K #-}
-- The allocation bound for the framed two-line lift, with row and column frames, for every square minor.
--
-- Setting. V is an integer r × m matrix. The lines A = (1,0), B = (0,1), C = (1,1) are the columns of
-- Λ₀ (`Arithmetic.AllocationLineInstance`). Column group i has the frame E_i = [ℓ_{fc i 0} | ℓ_{fc i 1}], two lines.
-- Row group j has an integer 2 × 2 matrix G_j with G_j · E′_j = I for some pair of lines E′_j = [ℓ_{fr j 0} | ℓ_{fr j 1}]
-- (`left-inverse`), so G_j = E′_j⁻¹. The framed lift has the blocks
--     W((j,a),(i,b)) = V(j,i) · (G_j · E_i)(a,b),
-- the matrix with blocks v_ji E′_j⁻¹ E_i of the G4 frame construction. Row groups are indexed by toℕ j.
--
-- Theorem (`framed-bound`). For every k, rows ρ and columns σ : Fin k → expanded indices,
--     |det W_{ρ,σ}| ≤ ∏_s Σ_j |V(j , col s)|,      col s the original column of σ s.
-- No rank, injectivity of σ, full-block shape or row count is assumed.
--
-- Proof. Row group j sees the lines through Λ_j = G_j · Λ₀. Its columns fr j are e₀, e₁ (`left-inverse`), and
-- every 2 × 2 minor of Λ_j with distinct columns is det G_j · det Λ₀[c] ∈ {−1, 0, 1}: det G_j · det E′_j = 1.
-- So `Arithmetic.LineMinorBound.Family.minor-bound` applies; W_{ρ,σ} is the transpose of its minor.
--
-- Union of lines over different row groups need not be unit-minored (G_j Λ₀ contains (−1,1) when E′_j = [A|C]):
-- this is why the bound needs lines per row group and does not follow from `LineMinorBound.minor-bound`.
module Arithmetic.FramedLiftBound where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; 1ℤ)
import Data.Integer.Properties as IP
open import Data.Vec.Base using (tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; _·_; I)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; det-mul; det-identity)
open import Matrix.Determinant.Transpose IP.+-*-commutativeRing using (det-transpose)
open import Matrix.IncidenceMinors using (Small; Injection; δ)
open import Arithmetic.IncidenceMixture using (volume)
open import Arithmetic.LineMinorUnit using (abs-small; small-of-abs; unit-abs)
open import Arithmetic.AllocationLineInstance using (Λ₀; Hinj₀)
import Arithmetic.LineMinorBound as LMB

private
  -- δ b a on Fin 2 is the identity matrix I.
  δ-I : ∀ (a b : Fin 2) → δ b a ≡ I a b
  δ-I F.zero F.zero = refl
  δ-I F.zero (F.suc F.zero) = refl
  δ-I (F.suc F.zero) F.zero = refl
  δ-I (F.suc F.zero) (F.suc F.zero) = refl

module Frames {r m : ℕ} (V : Matrix r m)
  (G : ℕ → Matrix 2 2) (fr : ℕ → Fin 2 → Fin 3)
  (left-inverse : ∀ l a i → (G l · Λ₀) i (fr l a) ≡ δ a i)
  (fc : Fin m → Fin 2 → Fin 3) where

  -- Lines of row group l, and the column frames.
  Λ : ℕ → Fin 2 → Fin 3 → ℤ
  Λ l = G l · Λ₀

  E : Fin m → Matrix 2 2
  E i x b = Λ₀ x (fc i b)

  W : Matrix (r ℕ.* 2) (m ℕ.* 2)
  W l l′ = V (LMB.qt {r} {2} l) (LMB.qt {m} {2} l′) Z.* (G (toℕ (LMB.qt {r} {2} l)) · E (LMB.qt {m} {2} l′)) (LMB.rm {r} {2} l) (LMB.rm {m} {2} l′)

  private
    Efr : ℕ → Matrix 2 2
    Efr l x a = Λ₀ x (fr l a)

    det-G-unit : ∀ l → ∣ det (G l) ∣ ℕ.≤ 1
    det-G-unit l = unit-abs (det (G l)) (det (Efr l))
      (trans (sym (det-mul (G l) (Efr l)))
        (trans (det-cong (λ i a → trans (left-inverse l a i) (δ-I i a))) (det-identity 2)))

    Hinj : ∀ l (c : Fin 2 → Fin 3) → Injection c → Small (det (λ i j → Λ l i (c j)))
    Hinj l c inj = small-of-abs _ (NP.≤-trans (NP.≤-reflexive
        (trans (cong ∣_∣ (det-mul (G l) (λ x j → Λ₀ x (c j)))) (IP.abs-* (det (G l)) _)))
      (NP.*-mono-≤ (det-G-unit l) (abs-small (Hinj₀ c inj))))

  framed-bound : ∀ {k} (ρ : Fin k → Fin (r ℕ.* 2)) (σ : Fin k → Fin (m ℕ.* 2)) →
    ∣ det (λ t s → W (ρ t) (σ s)) ∣ ℕ.≤ volume (tabulate (λ s j → V j (LMB.qt {m} {2} (σ s))))
  framed-bound ρ σ = subst (λ z → ∣ z ∣ ℕ.≤ _) (det-transpose (λ t s → W (ρ t) (σ s)))
    (LMB.Family.minor-bound Λ fr left-inverse Hinj V (λ s → LMB.qt {m} {2} (σ s))
      (λ s → fc (LMB.qt {m} {2} (σ s)) (LMB.rm {m} {2} (σ s))) ρ)
