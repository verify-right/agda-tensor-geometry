{-# OPTIONS --safe --without-K #-}
-- A greedy column sequence of length r, built by recursion.
--
-- Hypothesis `exist`: at every step k < r, from any state with a nonzero k-minor A_{R,C} there is a column j and
-- a row selection I′ with a nonzero (k+1)-minor on (j, C). Under it, the recursion
--     state k+1 = (C ++ [j*], I*)       with j* a highest-score good column (`GreedyColumnChoice.choose`)
-- yields c_0, …, c_{r-1} (`c`) and row selections such that every stage k < r is admissible
-- (`GreedyStage.Stage`). Consequently `stage-threshold-seq`: any k+1 columns with a nonzero (k+1)-minor include
-- one of score ≤ x(c_k), for all k < r. The recursion keeps the kept columns as a function Fin k → Fin n and
-- appends with `FinSnoc.snoc`; `coherence` shows that stage k's columns are c_0…c_{k-1}.
-- `exist` is not derived here: for r at most the rank of A it follows from basis extension.
module Arithmetic.GreedySequence where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open NP using (≤-trans; n≤1+n; ≤-irrelevant)
open import Data.Fin.Base as Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_<_ to _<ℤ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; ∃; Σ; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; I)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong; det-identity)
open import Arithmetic.FiniteFunctionSearch using (cons)
open import Arithmetic.FinSnoc using (snoc; rot; snoc-rot; rot-inj; snoc-agree)
open import Arithmetic.ColumnReindexNonzero using (det-column-reindex-nonzero)
open import Arithmetic.GreedyColumnChoice using (Good; extC; choose)
open import Arithmetic.GreedyStage using (ext; Stage; stage-threshold)

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) where

  -- k kept columns, k rows, and a nonzero k-minor on them.
  record State (k : ℕ) : Set where
    constructor state
    field
      cols : Fin k → Fin n
      rows : Fin k → Fin m
      nonzero : det (λ p q → A (rows p) (cols q)) ≢ + 0
  open State

  rows0 : Fin 0 → Fin m
  rows0 ()

  cols0 : Fin 0 → Fin n
  cols0 ()

  initial : State 0
  initial = state cols0 rows0 nz0
    where
      one≢zero : + 1 ≢ + 0
      one≢zero ()
      nz0 : det (λ p q → A (rows0 p) (cols0 q)) ≢ + 0
      nz0 e = one≢zero (trans (sym (det-identity 0))
                (trans (det-cong {n = 0} {M = I} {N = λ p q → A (rows0 p) (cols0 q)} (λ ())) e))

  cons≡extC : ∀ {k} (C : Fin k → Fin n) j t → cons j C t ≡ extC A x k C j t
  cons≡extC C j fz = refl
  cons≡extC C j (fs t) = refl

  -- Append a good column.
  step : ∀ {k} (s : State k) (j : Fin n) (I : Fin (suc k) → Fin m) → Good A x k (cols s) j I → State (suc k)
  step {k} s j I good = state (snoc (cols s) j) I nz
    where
      M : Matrix (suc k) (suc k)
      M a b = A (I a) (extC A x k (cols s) j b)
      eq : ∀ a b → A (I a) (snoc (cols s) j b) ≡ M a (rot b)
      eq a b = trans (cong (A (I a)) (snoc-rot (cols s) j b)) (cong (A (I a)) (cons≡extC (cols s) j (rot b)))
      nz : det (λ p q → A (I p) (snoc (cols s) j q)) ≢ + 0
      nz z = det-column-reindex-nonzero rot rot-inj M good (trans (sym (det-cong eq)) z)

  module Chain (r : ℕ) (d : Fin n)
    (exist : ∀ k → suc k ℕ.≤ r → ∀ (s : State k) → ∃ λ j → ∃ λ I′ → Good A x k (cols s) j I′) where

    pr : ∀ {k} → suc k ℕ.≤ r → k ℕ.≤ r
    pr = ≤-trans (n≤1+n _)

    pick : ∀ k → suc k ℕ.≤ r → (s : State k) → _
    pick k lt s = choose A x k (cols s) (exist k lt s)

    S : ∀ k → k ℕ.≤ r → State k
    S zero _ = initial
    S (suc k) lt = step (S k (pr lt)) (proj₁ ch) (proj₁ (proj₁ (proj₂ ch))) (proj₂ (proj₁ (proj₂ ch)))
      where ch = pick k lt (S k (pr lt))

    newcol : ∀ k → suc k ℕ.≤ r → Fin n
    newcol k lt = proj₁ (pick k lt (S k (pr lt)))

    pickcol : ∀ k → Dec (suc k ℕ.≤ r) → Fin n
    pickcol k (yes lt) = newcol k lt
    pickcol k (no _) = d

    c : ℕ → Fin n
    c k = pickcol k (suc k NP.≤? r)

    pickcol-yes : ∀ k (dec : Dec (suc k ℕ.≤ r)) (lt : suc k ℕ.≤ r) → pickcol k dec ≡ newcol k lt
    pickcol-yes k (yes p) lt = cong (newcol k) (≤-irrelevant p lt)
    pickcol-yes k (no ¬p) lt = ⊥-elim (¬p lt)

    c-def : ∀ k (lt : suc k ℕ.≤ r) → c k ≡ newcol k lt
    c-def k lt = pickcol-yes k (suc k NP.≤? r) lt

    coherence : ∀ k (lt : k ℕ.≤ r) (q : Fin k) → cols (S k lt) q ≡ c (toℕ q)
    coherence zero lt ()
    coherence (suc k) lt = snoc-agree (cols (S k (pr lt))) c (newcol k lt) (coherence k (pr lt)) (c-def k lt)

    rowsAt : ∀ k → k ℕ.≤ r → Fin k → Fin m
    rowsAt k lt = rows (S k lt)

    stage : ∀ k (lt : suc k ℕ.≤ r) → Stage A x c k (rowsAt k (pr lt))
    stage k lt = record { nonzero = nz ; maximal = mx }
      where
        s = S k (pr lt)
        ch = pick k lt s
        nz : det (λ p q → A (rows s p) (c (toℕ q))) ≢ + 0
        nz z = nonzero s (trans (det-cong (λ p q → cong (A (rows s p)) (coherence k (pr lt) q))) z)
        mx : ∀ j → x (c k) <ℤ x j → ∀ (I′ : Fin (suc k) → Fin m) →
             det (λ a b → A (I′ a) (ext A x c j b)) ≡ + 0
        mx j hj I′ = trans (det-cong {M = λ a b → A (I′ a) (ext A x c j b)} {N = λ a b → A (I′ a) (extC A x k (cols s) j b)}
                             (λ a b → cong (A (I′ a)) (agree b)))
                           (proj₂ (proj₂ ch) j (subst′ hj) I′)
          where
            agree : ∀ b → ext A x c j b ≡ extC A x k (cols s) j b
            agree fz = refl
            agree (fs b) = sym (coherence k (pr lt) b)
            subst′ : x (c k) <ℤ x j → x (proj₁ ch) <ℤ x j
            subst′ h = trans′ (cong (λ t → (x t <ℤ x j)) (c-def k lt)) h
              where trans′ : ∀ {P Q : Set} → P ≡ Q → P → Q
                    trans′ refl p = p

    -- Every k+1 columns with a nonzero (k+1)-minor include one of score at most x(c_k), for k < r.
    sequence-threshold : ∀ k → suc k ℕ.≤ r → ∀ (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
      det (λ a b → A (I a) (J b)) ≢ + 0 → ∃ λ q → x (J q) ℤ.≤ x (c k)
    sequence-threshold k lt = stage-threshold A x c (rowsAt k (pr lt)) (stage k lt)
