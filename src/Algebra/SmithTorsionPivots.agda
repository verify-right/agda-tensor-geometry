{-# OPTIONS --safe --without-K #-}
-- Torsion presentations have nonzero pivots.
--
-- Let R have no zero divisors and 1 ≠ 0. Let P be a p × b matrix, and suppose every
-- generator eⱼ of Rᵇ has a nonzero multiple dⱼ·eⱼ in the row space of P (the module Rᵇ/row P is
-- torsion). Then the first b pivots of every Smith form U·P·V = D are nonzero.
--
-- Proof. If pivot i is zero, column i of D vanishes, so P·w = 0 for the i-th column w of V.
-- Then dⱼ·wⱼ = (xⱼ·P)·w = 0, hence wⱼ = 0 for all j, contradicting V⁻¹·V = I.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SmithTorsionPivots {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Product.Base using (_,_; Σ; _×_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; I; sum; sum-cong-≋; sum-zero; delta-left)
open import Matrix.Equivalence R using (Equivalent; Invertible; left-factor; right-factor; left-invertible; right-invertible; certificate)
open Invertible
import Algebra.SmithShape R as SS
open import Algebra.SmithDivisors R using (factor)

-- A vanishing pivot kills its whole column.
column-zero : ∀ {m n} {D : Matrix m n} (s : SS.Smith D) (i : Fin n) →
  factor s (toℕ i) ≈ 0# → ∀ l → D l i ≈ 0#
column-zero (SS.no-rows D) i h ()
column-zero (SS.no-cols D) () h l
column-zero (SS.zeros D z) i h l = z l i
column-zero (SS.pivot d D nz e dv s) zero h l = ⊥-elim (nz h)
column-zero (SS.pivot d D nz e dv s) (suc i) h zero = e zero (suc i)
column-zero (SS.pivot d D nz e dv s) (suc i) h (suc l) = trans (e (suc l) (suc i)) (column-zero s i h l)

private
  I-diagonal : ∀ {n} (i : Fin n) → I i i ≈ 1#
  I-diagonal zero = refl
  I-diagonal (suc i) = I-diagonal i

  sum-zeros : ∀ {n} (f : Fin n → Carrier) → (∀ l → f l ≈ 0#) → sum f ≈ 0#
  sum-zeros {n} f z = trans (sum-cong-≋ z) (sum-zero n)

module _ (no-zero-divisors : ∀ {x y} → x * y ≈ 0# → x ≈ 0# ⊎ y ≈ 0#) (nontrivial : ¬ (1# ≈ 0#))
         {p b : ℕ} {A D : Matrix p b} (e : Equivalent A D) (s : SS.Smith D)
         (torsion : ∀ (j : Fin b) → ∃ λ d → ¬ (d ≈ 0#) ×
                      ∃ λ (X : Matrix 1 p) → ∀ k → (X · A) zero k ≈ d * I j k) where
  private
    U = left-factor e ; V = right-factor e
    Ui = inverse (left-invertible e) ; Vi = inverse (right-invertible e)

    A·V≋Ui·D : A · V ≋ Ui · D
    A·V≋Ui·D = ≋-trans (≋-sym (·-identityˡ (A · V)))
      (≋-trans (·-cong {A = I} (≋-sym (left (left-invertible e))) ≋-refl)
      (≋-trans (·-assoc Ui U (A · V))
      (·-cong {A = Ui} ≋-refl (≋-trans (≋-sym (·-assoc U A V)) (certificate e)))))
    -- (an extra associativity step is absorbed by the reassociation above)

  nonzero-pivot : ∀ (i : Fin b) → ¬ (factor s (toℕ i) ≈ 0#)
  nonzero-pivot i h = nontrivial (trans (sym (I-diagonal i))
    (trans (sym (left (right-invertible e) i i))
      (sum-zeros _ (λ t → trans (*-congˡ (V-zero t)) (zeroʳ _)))))
    where
    AV-zero : ∀ l → (A · V) l i ≈ 0#
    AV-zero l = trans (A·V≋Ui·D l i) (sum-zeros _ (λ q → trans (*-congˡ (column-zero s i h q)) (zeroʳ _)))

    scaled-zero : ∀ j d (X : Matrix 1 p) → (∀ k → (X · A) zero k ≈ d * I j k) → d * V j i ≈ 0#
    scaled-zero j d X xa = begin
      d * V j i ≈⟨ sym (delta-left j (λ t → d * V t i)) ⟩
      sum (λ t → I j t * (d * V t i)) ≈⟨ sum-cong-≋ (λ t → trans (sym (swap t)) (*-congʳ (sym (xa t)))) ⟩
      ((X · A) · V) zero i ≈⟨ ·-assoc X A V zero i ⟩
      (X · (A · V)) zero i ≈⟨ sum-zeros _ (λ l → trans (*-congˡ (AV-zero l)) (zeroʳ _)) ⟩
      0# ∎
      where swap : ∀ t → (d * I j t) * V t i ≈ I j t * (d * V t i)
            swap t = trans (*-congʳ (*-comm d _)) (*-assoc _ d _)

    V-zero : ∀ j → V j i ≈ 0#
    V-zero j with torsion j
    ... | d , d≢0 , X , xa with no-zero-divisors (scaled-zero j d X xa)
    ... | inj₁ d0 = ⊥-elim (d≢0 d0)
    ... | inj₂ v0 = v0
