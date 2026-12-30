{-# OPTIONS --safe --without-K #-}
-- A single greedy chain gives witnesses for every prefix. To see the
-- grades decrease, remove the penultimate column of a nonzero minor.
-- The last column was therefore available one step earlier.
module Arithmetic.GreedyGrades where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; inject₁; fromℕ; toℕ; punchIn) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as F
open import Data.Integer.Base using (ℤ; +_; _≤_; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Arithmetic.ColumnReindexNonzero using (det-column-reindex-nonzero)
open import Arithmetic.MinorDescent using (minor-step)
open import Arithmetic.GreedyStage using (Stage; ext)
open import Arithmetic.GreedySequence using (State; module Chain)
open import Arithmetic.GreedyExistence using (exist)
open import Arithmetic.PrefixMatrixBound using (wsum-sumZ)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Finite.SumZ using (sumZ)

private
  -- Rotate the last element to the front.
  front : ∀ {k} → Fin (suc k) → Fin (suc k)
  front {k} fz = fromℕ k
  front (fs i) = inject₁ i

  order : ∀ {k} → Fin (suc (suc k)) → Fin (suc (suc k))
  order fz = inject₁ (front fz)
  order (fs fz) = front fz
  order (fs (fs i)) = inject₁ (front (fs i))

  order-inj : ∀ {k} {i j : Fin (suc (suc k))} → order i ≡ order j → i ≡ j
  order-inj {i = fz} {fz} e = refl
  order-inj {i = fz} {fs fz} e = ⊥-elim (F.fromℕ≢inject₁ (sym e))
  order-inj {i = fz} {fs (fs j)} e = ⊥-elim (F.fromℕ≢inject₁ (F.inject₁-injective e))
  order-inj {i = fs fz} {fz} e = ⊥-elim (F.fromℕ≢inject₁ e)
  order-inj {i = fs fz} {fs fz} e = refl
  order-inj {i = fs fz} {fs (fs j)} e = ⊥-elim (F.fromℕ≢inject₁ e)
  order-inj {i = fs (fs i)} {fz} e = ⊥-elim (F.fromℕ≢inject₁ (F.inject₁-injective (sym e)))
  order-inj {i = fs (fs i)} {fs fz} e = ⊥-elim (F.fromℕ≢inject₁ (sym e))
  order-inj {i = fs (fs i)} {fs (fs j)} e =
    cong fs (cong fs (F.inject₁-injective (F.inject₁-injective e)))

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) where
  private
    earlier : ∀ (c : ℕ → Fin n) k {R} → Stage A x c k R →
      (I : Fin (suc (suc k)) → Fin m) →
      det (λ a b → A (I a) (c (toℕ b))) ≢ 0ℤ → x (c (suc k)) ≤ x (c k)
    earlier c k st I ne = Z.≮⇒≥ λ lt → nz
      (trans (det-cong eq) (trans (det-transpose D) (Stage.maximal st (c (suc k)) lt rows)))
      where
      M : Matrix (suc (suc k)) (suc (suc k))
      M a b = A (I a) (c (toℕ (order b)))

      open import Data.Product.Base using (proj₁; proj₂)
      pair = minor-step (λ a b → M b a)
        (λ z → det-column-reindex-nonzero order order-inj
          (λ a b → A (I a) (c (toℕ b))) ne (trans (sym (det-transpose M)) z))
      nz = proj₂ pair
      rows = λ a → I (punchIn (proj₁ pair) a)
      D : Matrix (suc k) (suc k)
      D a b = A (rows a) (ext A x c (c (suc k)) b)
      eq : ∀ a b → M (punchIn (proj₁ pair) b) (fs a) ≡ D b a
      eq fz b = cong (λ j → A (rows b) (c j)) (F.toℕ-fromℕ (suc k))
      eq (fs i) b = cong (λ j → A (rows b) (c j))
        (trans (F.toℕ-inject₁ (inject₁ i)) (F.toℕ-inject₁ i))

  record Grades (r : ℕ) : Set where
    field
      g : ℕ → ℤ
      desc : ∀ k → suc k <ₙ r → g (suc k) ≤ g k
      attain : ∀ k → k ≤ₙ r → ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) →
        det (λ a b → A (I a) (J b)) ≢ 0ℤ × wsum (λ b → x (J b)) ≡ sumZ k g
      threshold : ∀ k → k <ₙ r → ∀ (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
        det (λ a b → A (I a) (J b)) ≢ 0ℤ → ∃ λ j → x (J j) ≤ g k

  grades : ∀ r (I : Fin r → Fin m) (J : Fin r → Fin n) →
    det (λ a b → A (I a) (J b)) ≢ 0ℤ → Grades r
  grades zero I J nz = record
    { g = λ _ → 0ℤ
    ; desc = λ _ ()
    ; attain = λ { zero _ → I , J , nz , refl }
    ; threshold = λ _ ()
    }
  grades (suc r) I J nz = record
    { g = λ k → x (c k)
    ; desc = λ k h → earlier c k (stage k (N.<⇒≤ h)) (rowsAt _ h) (good _ h)
    ; attain = λ k h → rowsAt k h , (λ b → c (toℕ b)) , good k h , wsum-sumZ k (λ i → x (c i))
    ; threshold = sequence-threshold
    }
    where
    open Chain A x (suc r) (J fz) (exist A x (suc r) (J fz) I J nz)
    good : ∀ k (h : k ≤ₙ suc r) → det (λ a b → A (rowsAt k h a) (c (toℕ b))) ≢ 0ℤ
    good k h z = State.nonzero (S k h)
      (trans (det-cong (λ a b → cong (A (rowsAt k h a)) (coherence k h b))) z)
