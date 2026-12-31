{-# OPTIONS --safe --without-K #-}
-- The three lines of `Arithmetic.AllocationBound` as columns of one integer matrix.
--
-- The lines A = (1,0), B = (0,1), C = (1,1) are the columns of Λ₀ = [[1,0,1],[0,1,1]]. The basis vectors
-- e₀, e₁ are columns of Λ₀ (β₀), and every 2 × 2 minor of Λ₀ with distinct columns is in {−1, 0, 1}.
-- So `Arithmetic.LineMinorBound.minor-bound` applies to Λ₀ and gives `AllocationBound.minor-bound` again:
-- `recovered` has the statement of `AllocationBound.minor-bound`.
module Arithmetic.AllocationLineInstance where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; 0ℤ; 1ℤ)
import Data.Integer.Properties as IP
open import Data.Vec.Base using (tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix)
open import Matrix.IncidenceMinors using (Small; Injection; δ; hit; miss; pos; neg)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.IncidenceMixture using (volume)
import Arithmetic.AllocationBound as AB
import Arithmetic.LineMinorBound as LMB

------------------------------------------------------------------------
-- The matrix Λ₀ = [[1,0,1],[0,1,1]], the basis positions, and the line index.

Λ₀ : Fin 2 → Fin 3 → ℤ
Λ₀ F.zero F.zero = 1ℤ
Λ₀ F.zero (F.suc F.zero) = 0ℤ
Λ₀ F.zero (F.suc (F.suc F.zero)) = 1ℤ
Λ₀ (F.suc F.zero) F.zero = 0ℤ
Λ₀ (F.suc F.zero) (F.suc F.zero) = 1ℤ
Λ₀ (F.suc F.zero) (F.suc (F.suc F.zero)) = 1ℤ

β₀ : Fin 2 → Fin 3
β₀ F.zero = F.zero
β₀ (F.suc F.zero) = F.suc F.zero

idx : AB.Line → Fin 3
idx AB.lineA = F.zero
idx AB.lineB = F.suc F.zero
idx AB.lineC = F.suc (F.suc F.zero)

-- The line vectors of `AllocationBound.vec` are the columns of Λ₀.
vec-Λ : ∀ ℓ a → AB.vec ℓ a ≡ Λ₀ a (idx ℓ)
vec-Λ AB.lineA F.zero = refl
vec-Λ AB.lineA (F.suc F.zero) = refl
vec-Λ AB.lineB F.zero = refl
vec-Λ AB.lineB (F.suc F.zero) = refl
vec-Λ AB.lineC F.zero = refl
vec-Λ AB.lineC (F.suc F.zero) = refl

unit₀ : ∀ a i → Λ₀ i (β₀ a) ≡ δ a i
unit₀ F.zero F.zero = sym (hit {m = 2} {i = F.zero} {j = F.zero} refl)
unit₀ F.zero (F.suc F.zero) = sym (miss {m = 2} {i = F.zero} {j = F.suc F.zero} (λ ()))
unit₀ (F.suc F.zero) F.zero = sym (miss {m = 2} {i = F.suc F.zero} {j = F.zero} (λ ()))
unit₀ (F.suc F.zero) (F.suc F.zero) = sym (hit {m = 2} {i = F.suc F.zero} {j = F.suc F.zero} refl)

------------------------------------------------------------------------
-- Hypothesis Hinj: the 2 × 2 minors of Λ₀ with distinct columns.

-- The column selection with values x, y. Every selection c : Fin 2 → Fin 3 equals this one.
sel₂ : Fin 3 → Fin 3 → Fin 2 → Fin 3
sel₂ x y F.zero = x
sel₂ x y (F.suc F.zero) = y

minor₀ : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℤ
minor₀ x y i j = Λ₀ i (sel₂ x y j)

-- The four determinants that are not zero, read from Λ₀ (each is computed by Agda's normaliser).
det-value : ∀ x y → (x ≡ y → ⊥) → Small (det (minor₀ x y))
det-value F.zero F.zero ne = ⊥-elim (ne refl)
det-value F.zero (F.suc F.zero) _ = pos
det-value F.zero (F.suc (F.suc F.zero)) _ = pos
det-value (F.suc F.zero) F.zero _ = neg
det-value (F.suc F.zero) (F.suc F.zero) ne = ⊥-elim (ne refl)
det-value (F.suc F.zero) (F.suc (F.suc F.zero)) _ = neg
det-value (F.suc (F.suc F.zero)) F.zero _ = neg
det-value (F.suc (F.suc F.zero)) (F.suc F.zero) _ = pos
det-value (F.suc (F.suc F.zero)) (F.suc (F.suc F.zero)) ne = ⊥-elim (ne refl)

noZS : (F.zero {n = 1}) ≡ F.suc (F.zero {n = 0}) → ⊥
noZS ()

Hinj₀ : ∀ (c : Fin 2 → Fin 3) → Injection c → Small (det (λ i j → Λ₀ i (c j)))
Hinj₀ c inj = subst Small (sym (det-cong {n = 2} (λ i j → cong (Λ₀ i) (pt j))))
  (det-value (c F.zero) (c (F.suc F.zero)) (λ e → noZS (inj e)))
  where
  pt : ∀ j → c j ≡ sel₂ (c F.zero) (c (F.suc F.zero)) j
  pt F.zero = refl
  pt (F.suc F.zero) = refl

------------------------------------------------------------------------
-- AllocationBound.minor-bound, recovered from LineMinorBound.minor-bound at Λ₀.

recovered : ∀ {r m k} (V : Matrix r m) (col : Fin k → Fin m) (lin : Fin k → AB.Line) (ρ : Fin k → Fin (r ℕ.* 2)) →
  ∣ det (AB.minor V col lin ρ) ∣ ℕ.≤ volume (tabulate (λ s j → V j (col s)))
recovered {r} V col lin ρ = NP.≤-trans (NP.≤-reflexive (cong ∣_∣ (det-cong (λ s t → entry s t))))
  (LMB.minor-bound Λ₀ β₀ unit₀ Hinj₀ V col (λ s′ → idx (lin s′)) ρ)
  where
  entry : ∀ s t → AB.minor V col lin ρ s t ≡ LMB.minor Λ₀ β₀ unit₀ Hinj₀ V col (λ s′ → idx (lin s′)) ρ s t
  entry s t = cong (λ x → V (F.quotient 2 (ρ t)) (col s) Z.* x) (vec-Λ (lin s) (F.remainder {r} 2 (ρ t)))
