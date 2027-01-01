{-# OPTIONS --safe --without-K #-}
-- Scored minors are invariant under frame changes that never move a row to a row of higher score.
--
-- Setting (`Arithmetic.FrameChangeBound`, prime q + 2). A is an integer m × n matrix with row scores h and column
-- scores x. L, L′ are integer m × m matrices with L′·L = I. L is score-compatible if L i j ≠ 0 implies h i ≤ h j
-- (`Compatible`): row i of L·A combines only rows of score at least h i.
-- Results: `dominates→` (L compatible): every nonzero minor of L·A is dominated by a nonzero minor of A on the same
-- columns; `dominates←` (L′ compatible): the converse. With both, D_k(L·A) = D_k(A) for all k and every prime.
-- Instances.
--   * Constant scores on groups with group-aligned frames (ties): compatible.
--   * Two-site frame rule: on a group of two rows (a, b) with h b ≤ h a, L = [[1,0],[ε,η]] (ε ∈ {0,±1}, η = ±1) and
--     the identity elsewhere: row b may take row a, never conversely. This is the change of the complementary line;
--     L⁻¹ has the same shape. `triangular` is the entry test: every off-diagonal nonzero entry goes to a row of at most
--     the source score.
-- Columns follow by transposition (`MinorRowOperation.score-transpose`).
open import Data.Nat.Base using (ℕ)
module Arithmetic.ScoreMonotoneFrame (q : ℕ) where

open import Data.Nat.Base using (ℕ; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _≤_; +≤+; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; I; ·-assoc; ·-identityˡ; ·-cong)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeLogLedger using (ord)
open import Arithmetic.FrameChangeBound q using (scale; score; frame-change)

module _ {m n : ℕ} (h : Fin m → ℤ) (t : ℕ) (x : Fin n → ℤ) where

  Compatible : Matrix m m → Set
  Compatible E = ∀ i j → E i j ≢ + 0 → h i ≤ h j

  private
    entry : ∀ E → Compatible E → ∀ i j → E i j ≢ + 0 → h i - 0ℤ ≤ h j + scale t (ord q (E i j))
    entry E cp i j ne = Z.≤-trans (Z.≤-reflexive (Z.+-identityʳ (h i)))
      (Z.≤-trans (cp i j ne) (Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityʳ (h j))))
        (Z.+-monoʳ-≤ (h j) (Z.≤-trans (+≤+ z≤n) (Z.≤-reflexive (Z.pos-* t (ord q (E i j))))))))

    zero-shift : ∀ k s → s + + k * 0ℤ ≡ s
    zero-shift k s = trans (cong (λ z → s + z) (Z.*-zeroʳ (+ k))) (Z.+-identityʳ s)

  dominates→ : ∀ (L : Matrix m m) → Compatible L → (A : Matrix m n) →
    ∀ {k} (R : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (L · A) (R a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → A (K a) (J b)) ≢ + 0 × score t h x (L · A) R J ≤ score t h x A K J
  dominates→ L cp A {k} R J nz with frame-change t h h x L A 0ℤ (entry L cp) R J nz
  ... | K , nzK , le = K , nzK , Z.≤-trans le (Z.≤-reflexive (zero-shift k (score t h x A K J)))

  dominates← : ∀ (L L′ : Matrix m m) → (∀ i j → (L′ · L) i j ≡ I i j) → Compatible L′ → (A : Matrix m n) →
    ∀ {k} (R : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (R a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → (L · A) (K a) (J b)) ≢ + 0 × score t h x A R J ≤ score t h x (L · A) K J
  dominates← L L′ inv cp′ A {k} R J nz = finish (frame-change t h h x L′ (L · A) 0ℤ (entry L′ cp′) R J nz′)
    where
    e : ∀ a b → (L′ · (L · A)) (R a) (J b) ≡ A (R a) (J b)
    e a b = trans (sym (·-assoc L′ L A (R a) (J b))) (trans (·-cong {B = A} {B′ = A} inv (λ _ _ → refl) (R a) (J b))
      (·-identityˡ A (R a) (J b)))
    nz′ : det (λ a b → (L′ · (L · A)) (R a) (J b)) ≢ + 0
    nz′ z = nz (trans (sym (det-cong e)) z)
    eqs : score t h x A R J ≡ score t h x (L′ · (L · A)) R J
    eqs = cong (λ D → wsum (λ a → h (R a)) + wsum (λ b → x (J b)) - scale t (ord q D)) (sym (det-cong e))
    finish : (∃ λ (K : Fin k → Fin m) → det (λ a b → (L · A) (K a) (J b)) ≢ + 0 ×
               score t h x (L′ · (L · A)) R J ≤ score t h x (L · A) K J + + k * 0ℤ) →
             ∃ λ (K : Fin k → Fin m) → det (λ a b → (L · A) (K a) (J b)) ≢ + 0 × score t h x A R J ≤ score t h x (L · A) K J
    finish (K , nzK , le) = K , nzK , Z.≤-trans (Z.≤-reflexive eqs) (Z.≤-trans le (Z.≤-reflexive (zero-shift k _)))

  -- Entry test for a lower-triangular change inside groups: nonzero entries only on the diagonal or from a row
  -- of at least the destination score.
  triangular : ∀ (L : Matrix m m) → (∀ i j → L i j ≢ + 0 → i ≡ j ⊎ h i ≤ h j) → Compatible L
  triangular L hyp i j ne = case (hyp i j ne)
    where
    case : (i ≡ j ⊎ h i ≤ h j) → h i ≤ h j
    case (inj₁ refl) = Z.≤-refl
    case (inj₂ le) = le
