{-# OPTIONS --safe --without-K #-}
-- Componentwise domination of column scores by greedy grades.
--
-- `column-subset`: if det A_{I,J} ≠ 0 for k rows I and k columns J, then every s of the columns J,
-- chosen by an injective σ : Fin s → Fin k, carry a nonzero s-minor det A_{R,J∘σ} ≠ 0.
-- Proof, by induction on k: if σ misses a column j, delete j by Laplace expansion along it
-- (`Arithmetic.PrefixValuationBound.Descent.drop-column`) and recurse; otherwise σ is a bijection
-- and reindexing the columns keeps the determinant nonzero (`det-column-reindex-nonzero`).
--
-- `dominate`: with greedy grades g (`Arithmetic.GreedyGrades.Grades`, rank r), let J be the columns
-- of any nonzero k-minor and s < r. Among any s+1 distinct columns of J, one has score ≤ g_s.
-- Equivalently, the (s+1)-th largest score of any independent column set is at most g_s: the greedy
-- grades dominate every independent set componentwise. Ties need no special treatment.
-- Reference: J. Oxley, Matroid Theory, 2nd ed., Lemma 1.8.3 and the greedy algorithm (§1.8);
-- Murota, Discrete Convex Analysis, §5.2.
module Arithmetic.GreedyDomination where

open import Data.Nat.Base using (ℕ; zero; suc; _<_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; punchIn; punchOut)
open import Data.Fin.Properties using (punchOut-injective; punchIn-punchOut; any?; all?; injective⇒≤)
import Data.Fin.Properties as F
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _≤_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (yes; no; ¬_; ¬?; Dec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.ColumnReindexNonzero using (det-column-reindex-nonzero)
open import Arithmetic.PrefixValuationBound using (module Descent)
open import Arithmetic.GreedyGrades using (Grades)

private
  -- The trivial valuation (v = 0, p^0 = 1, p^{w+1} = 0) suffices to delete columns.
  pw : ℕ → ℤ
  pw zero = + 1
  pw (suc _) = 0ℤ

  pw-div : ∀ {w w′} → w ≤ₙ w′ → pw w ∣ pw w′
  pw-div {zero} _ = Data.Integer.Divisibility.Signed.∣ᵤ⇒∣ (Data.Nat.Divisibility.1∣ _)
    where import Data.Nat.Divisibility
  pw-div {suc w} {zero} ()
  pw-div {suc w} {suc w′} _ = Data.Integer.Divisibility.Signed.∣-refl

  v : ℤ → ℕ
  v _ = 0

  vdiv : ∀ n → pw (v n) ∣ n
  vdiv n = Data.Integer.Divisibility.Signed.∣ᵤ⇒∣ (Data.Nat.Divisibility.1∣ _)
    where import Data.Nat.Divisibility

  vmax : ∀ {n w} → n ≢ + 0 → pw w ∣ n → w ≤ₙ v n
  vmax {w = zero} _ _ = N.≤-refl
  vmax {w = suc w} ne d = ⊥-elim (ne (Data.Integer.Divisibility.Signed.0∣⇒≡0 d))

module _ {m n : ℕ} (A : Matrix m n) where
  private
    open Descent pw v pw-div vdiv vmax A (λ _ → 0ℤ) using (drop-column)

    Inj : ∀ {s k} → (Fin s → Fin k) → Set
    Inj σ = ∀ {a b} → σ a ≡ σ b → a ≡ b

    -- An injection Fin s → Fin k with s ≢ k misses some element.
    missed : ∀ {s k} (σ : Fin s → Fin k) → Inj σ → s ≢ k → ∃ λ j → ∀ b → σ b ≢ j
    missed {s} {k} σ inj ne with any? (λ j → all? (λ b → ¬? (σ b F.≟ j)))
    ... | yes (j , h) = j , h
    ... | no none = ⊥-elim (ne (N.≤-antisym (injective⇒≤ inj) (injective⇒≤ τ-inj)))
      where
      hit : ∀ j → ∃ λ b → σ b ≡ j
      hit j with any? (λ b → σ b F.≟ j)
      ... | yes e = e
      ... | no miss = ⊥-elim (none (j , λ b e → miss (b , e)))
      τ : Fin k → Fin s
      τ j = proj₁ (hit j)
      τ-inj : ∀ {i j} → τ i ≡ τ j → i ≡ j
      τ-inj {i} {j} e = trans (sym (proj₂ (hit i))) (trans (cong σ e) (proj₂ (hit j)))

  column-subset : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ 0ℤ →
    ∀ {s} (σ : Fin s → Fin k) → (∀ {a b} → σ a ≡ σ b → a ≡ b) →
    ∃ λ (R : Fin s → Fin m) → det (λ a b → A (R a) (J (σ b))) ≢ 0ℤ
  column-subset {k} I J ne {s} σ inj = go k I J ne σ inj (s N.≟ k)
    where
    go : ∀ k (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ 0ℤ →
      (σ : Fin s → Fin k) → (∀ {a b} → σ a ≡ σ b → a ≡ b) → Dec (s ≡ k) →
      ∃ λ (R : Fin s → Fin m) → det (λ a b → A (R a) (J (σ b))) ≢ 0ℤ
    go k I J ne σ inj (yes refl) = I , det-column-reindex-nonzero σ inj (λ a b → A (I a) (J b)) ne
    go k I J ne σ inj (no s≢k) = step k I J ne σ inj (missed σ inj s≢k)
      where
      step : ∀ k (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ 0ℤ →
        (σ : Fin s → Fin k) → (∀ {a b} → σ a ≡ σ b → a ≡ b) → (∃ λ j → ∀ b → σ b ≢ j) →
        ∃ λ (R : Fin s → Fin m) → det (λ a b → A (R a) (J (σ b))) ≢ 0ℤ
      step zero I J ne σ inj (() , _)
      step (suc k) I J ne σ inj (j , miss) = R , λ z → nz (trans (det-cong same) z)
        where
        dropped = drop-column I J ne j
        I′ = proj₁ dropped
        σ′ : Fin s → Fin k
        σ′ b = punchOut (λ e → miss b (sym e))
        σ′-inj : ∀ {a b} → σ′ a ≡ σ′ b → a ≡ b
        σ′-inj {a} {b} e = inj (punchOut-injective {i = j} (λ e′ → miss a (sym e′)) (λ e′ → miss b (sym e′)) e)
        rec = go k I′ (λ y → J (punchIn j y)) (proj₁ (proj₂ dropped)) σ′ σ′-inj (s N.≟ k)
        R = proj₁ rec
        nz = proj₂ rec
        same : ∀ a b → A (R a) (J (punchIn j (σ′ b))) ≡ A (R a) (J (σ b))
        same a b = cong (λ c → A (R a) (J c)) (punchIn-punchOut (λ e → miss b (sym e)))

  dominate : ∀ {x : Fin n → ℤ} {r} (G : Grades A x r) {k} (I : Fin k → Fin m) (J : Fin k → Fin n) →
    det (λ a b → A (I a) (J b)) ≢ 0ℤ → ∀ s → s < r →
    (σ : Fin (suc s) → Fin k) → (∀ {a b} → σ a ≡ σ b → a ≡ b) →
    ∃ λ b → x (J (σ b)) ≤ Grades.g G s
  dominate G I J ne s lt σ inj with column-subset I J ne σ inj
  ... | R , nz = Grades.threshold G s lt R (J ∘ σ) nz
