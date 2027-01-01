{-# OPTIONS --safe --without-K #-}
-- Square minors of a labelled block-sparse matrix, for arbitrary row and column labels (step 1 of the
-- Lemma 3 generalisation).
--
-- `Arithmetic.BlockMinorBound.Params.bound` assumes monotone labels. Here the labels are arbitrary.
-- Sorting the rows by R and the columns by C (`Arithmetic.LabelSort.sorted`) gives injective maps σ, τ with
-- monotone labels R ∘ σ and C ∘ τ. Reindexing by σ and τ does not change |det| (`select-abs`, from the
-- permutation matrices of `Matrix.Selection`). Hence `bound-any` holds for all labels.
--
-- Use. For a labelled matrix with row labels R : Fin N → ℕ and column labels C : Fin M → ℕ, and selections
-- ι : Fin n → Fin N, κ : Fin n → Fin M, the square minor is `E (R ∘ ι) (C ∘ κ) (e ∘ κ) (c ∘ ι)` by definition of `E`.
-- So `bound-any` bounds every square minor of an arbitrary selection.
--
-- Reference: Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII §4 (determinant of a permutation matrix);
-- the sorting argument is the one of `Arithmetic.LabelSort`.
module Arithmetic.SelectedMinorBound where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; 1ℤ)
import Data.Integer.Properties as IP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; det-mul; det-identity)
open import Matrix.Selection (CommutativeRing.semiring IP.+-*-commutativeRing)
  using (rowsAt; colsAt; select; rowsAt-colsAt)
open import Matrix.IncidenceMinors using (Small; Injection; δ)
import Arithmetic.LabelSort as LS
import Arithmetic.BlockMinorBound as BMB

------------------------------------------------------------------------
-- Permutation matrices have |det| = 1, and reindexing keeps |det|.

module _ {n : ℕ} where

  -- For injective f, det(rowsAt f) · det(colsAt f) = 1.
  perm-prod : (f : Fin n → Fin n) → (∀ {i j} → f i ≡ f j → i ≡ j) →
    det (rowsAt f) Z.* det (colsAt f) ≡ 1ℤ
  perm-prod f inj = trans (sym (det-mul (rowsAt f) (colsAt f)))
    (trans (det-cong (rowsAt-colsAt f inj)) (det-identity n))

  perm-abs : (f : Fin n → Fin n) → (∀ {i j} → f i ≡ f j → i ≡ j) →
    (∣ det (rowsAt f) ∣ ≡ 1) × (∣ det (colsAt f) ∣ ≡ 1)
  perm-abs f inj = (NP.m*n≡1⇒m≡1 (∣ det (rowsAt f) ∣) (∣ det (colsAt f) ∣) abs-prod)
    , (NP.m*n≡1⇒n≡1 (∣ det (rowsAt f) ∣) (∣ det (colsAt f) ∣) abs-prod)
    where
    abs-prod : (∣ det (rowsAt f) ∣) ℕ.* (∣ det (colsAt f) ∣) ≡ 1
    abs-prod = trans (sym (IP.abs-* (det (rowsAt f)) (det (colsAt f))))
      (cong ∣_∣ (perm-prod f inj))

  finish : ∀ (a b c : ℕ) → a ≡ 1 → c ≡ 1 → (a ℕ.* b) ℕ.* c ≡ b
  finish a b c refl refl = trans (cong (λ x → x ℕ.* 1) (NP.*-identityˡ b)) (NP.*-identityʳ b)

  -- |det (M ∘ (f × g))| = |det M| for injective f and g.
  select-abs : (M : Matrix n n) (f g : Fin n → Fin n) →
    (∀ {i j} → f i ≡ f j → i ≡ j) → (∀ {i j} → g i ≡ g j → i ≡ j) →
    ∣ det (λ i t → M (f i) (g t)) ∣ ≡ ∣ det M ∣
  select-abs M f g inj-f inj-g =
    trans (cong ∣_∣ det-eq)
      (trans (IP.abs-* (det (rowsAt f) Z.* det M) (det (colsAt g)))
        (trans (cong (λ x → x ℕ.* ∣ det (colsAt g) ∣) (IP.abs-* (det (rowsAt f)) (det M)))
          (finish _ _ _ (proj₁ (perm-abs f inj-f)) (proj₂ (perm-abs g inj-g)))))
    where
    det-eq : det (λ i t → M (f i) (g t)) ≡ (det (rowsAt f) Z.* det M) Z.* det (colsAt g)
    det-eq = trans (det-cong (λ i t → sym (select f M g i t)))
      (trans (det-mul (rowsAt f · M) (colsAt g)) (cong (λ x → x Z.* det (colsAt g)) (det-mul (rowsAt f) M)))

------------------------------------------------------------------------
-- Arbitrary labels.

-- Lines depending on the block label, as in `BlockMinorBound.Family`.
module Family {d p : ℕ} (Λ : ℕ → Fin d → Fin p → ℤ) (β : ℕ → Fin d → Fin p)
  (unit : ∀ l a i → Λ l i (β l a) ≡ δ a i)
  (Hinj : ∀ l (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ l i (c j)))) where

  open BMB.Family Λ β unit Hinj using (E; bound)

  -- Every square minor E R C e c has |det| ≤ 1, for arbitrary labels R, C.
  bound-any : ∀ {n} (R C : Fin n → ℕ) (e : Fin n → Fin d) (c : Fin n → Fin p) →
    ∣ det (E R C e c) ∣ ≤ 1
  bound-any {n} R C e c = bound-sorted (LS.sorted n R) (LS.sorted n C)
    where
    bound-sorted : (Σr : ∃ (λ σ → LS.Inj σ × LS.Mono σ R)) → (Σc : ∃ (λ τ → LS.Inj τ × LS.Mono τ C)) →
      ∣ det (E R C e c) ∣ ≤ 1
    bound-sorted (σ , σ-inj , σ-mono) (τ , τ-inj , τ-mono) = NP.≤-trans
      (NP.≤-reflexive (sym (select-abs (E R C e c) σ τ σ-inj τ-inj)))
      (bound n (λ i → R (σ i)) (λ t → C (τ t)) (λ t → e (τ t)) (λ i → c (σ i)) σ-mono τ-mono)

module Any {d p : ℕ} (Λ : Fin d → Fin p → ℤ) (β : Fin d → Fin p)
  (unit : ∀ a i → Λ i (β a) ≡ δ a i)
  (Hinj : ∀ (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ i (c j)))) =
  Family (λ _ → Λ) (λ _ → β) (λ _ → unit) (λ _ → Hinj)
