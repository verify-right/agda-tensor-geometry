{-# OPTIONS --safe --without-K #-}
-- Scored minors under group-aligned frames with constant group scores.
--
-- Setting. The rows of A (m × n, integer) are split into groups by γ : Fin m → Fin c, and the row
-- score is constant on groups: h i = w (γ i). L and L′ are integer m × m matrices with L′·L = I, both
-- group-aligned: L i j ≠ 0 or L′ i j ≠ 0 only if γ i = γ j (block-diagonal after sorting the rows).
-- Score of a k-minor: Σ_a h(I a) + Σ_b x(J b) − t·v_p(det), at p = q + 2 (`Arithmetic.FrameChangeBound`).
-- Results:
--   `group-dominates→`: every nonzero minor of L·A is dominated by a nonzero minor of A on the same columns.
--   `group-dominates←`: every nonzero minor of A is dominated by a nonzero minor of L·A on the same columns.
-- Hence the scored maxima D_k of A and L·A agree for every k and every prime. Column groups follow by
-- transposition (`MinorRowOperation.score-transpose`). Proof: `FrameChangeBound.frame-change` with c = 0,
-- applied to L and to L′; the entry condition holds because h is constant on groups and valuations are
-- nonnegative. No compound-matrix decomposition is needed.
-- Both hypotheses matter: nonconstant scores within a group fail already for a 2 × 1 shear, and frames
-- mixing groups fail for U = [I₂ | I₂] (examples/python/scored_frame_regressions.py).

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _≤_; +≤+; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; I; ·-assoc; ·-identityˡ; ·-cong)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeLogLedger using (ord)
module Arithmetic.GroupFrameInvariance (q : ℕ) where

open import Arithmetic.FrameChangeBound q using (scale; score; frame-change)

module _ {m n c : ℕ} (γ : Fin m → Fin c) (w : Fin c → ℤ) (t : ℕ) (x : Fin n → ℤ) where
  -- Constant score on each group, and frames that do not mix groups.
  h : Fin m → ℤ
  h i = w (γ i)

  Aligned : Matrix m m → Set
  Aligned E = ∀ i j → E i j ≢ + 0 → γ i ≡ γ j

  private

    entry : ∀ E → Aligned E → ∀ i j → E i j ≢ + 0 → h i - 0ℤ ≤ h j + scale t (ord q (E i j))
    entry E al i j ne = Z.≤-trans (Z.≤-reflexive (trans (Z.+-identityʳ (h i)) (cong w (al i j ne))))
      (Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityʳ (h j))))
        (Z.+-monoʳ-≤ (h j) (Z.≤-trans (+≤+ Data.Nat.Base.z≤n) (Z.≤-reflexive (Z.pos-* t (ord q (E i j)))))))
      where import Data.Nat.Base

    zero-shift : ∀ k s → s + + k * 0ℤ ≡ s
    zero-shift k s = trans (cong (λ z → s + z) (Z.*-zeroʳ (+ k))) (Z.+-identityʳ s)

  group-dominates→ : ∀ (L : Matrix m m) → Aligned L → (A : Matrix m n) →
    ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (L · A) (I a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → A (K a) (J b)) ≢ + 0 × score t h x (L · A) I J ≤ score t h x A K J
  group-dominates→ L al A {k} I J nz with frame-change t h h x L A 0ℤ (entry L al) I J nz
  ... | K , nzK , le = K , nzK , Z.≤-trans le (Z.≤-reflexive (zero-shift k (score t h x A K J)))

  private
    same : ∀ (L L′ : Matrix m m) → (∀ i j → (L′ · L) i j ≡ I i j) → (A : Matrix m n) →
      ∀ i j → (L′ · (L · A)) i j ≡ A i j
    same L L′ inv A i j = trans (sym (·-assoc L′ L A i j)) (trans (·-cong {B = A} {B′ = A} inv (λ _ _ → refl) i j) (·-identityˡ A i j))

  group-dominates← : ∀ (L L′ : Matrix m m) → (∀ i j → (L′ · L) i j ≡ I i j) → Aligned L′ → (A : Matrix m n) →
    ∀ {k} (R : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (R a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → (L · A) (K a) (J b)) ≢ + 0 × score t h x A R J ≤ score t h x (L · A) K J
  group-dominates← L L′ inv al′ A {k} R J nz = finish (frame-change t h h x L′ (L · A) 0ℤ (entry L′ al′) R J nz′)
    where
    e : ∀ a b → (L′ · (L · A)) (R a) (J b) ≡ A (R a) (J b)
    e a b = same L L′ inv A (R a) (J b)
    nz′ : det (λ a b → (L′ · (L · A)) (R a) (J b)) ≢ + 0
    nz′ z = nz (trans (sym (det-cong e)) z)
    eqs : score t h x A R J ≡ score t h x (L′ · (L · A)) R J
    eqs = cong (λ D → wsum (λ a → h (R a)) + wsum (λ b → x (J b)) - scale t (ord q D)) (sym (det-cong e))
    finish : (∃ λ (K : Fin k → Fin m) → det (λ a b → (L · A) (K a) (J b)) ≢ + 0 ×
               score t h x (L′ · (L · A)) R J ≤ score t h x (L · A) K J + + k * 0ℤ) →
             ∃ λ (K : Fin k → Fin m) → det (λ a b → (L · A) (K a) (J b)) ≢ + 0 × score t h x A R J ≤ score t h x (L · A) K J
    finish (K , nzK , le) = K , nzK , Z.≤-trans (Z.≤-reflexive eqs) (Z.≤-trans le (Z.≤-reflexive (zero-shift k _)))
