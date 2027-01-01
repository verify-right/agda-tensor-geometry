{-# OPTIONS --safe --without-K #-}
-- A local optimum at size k+1 contains a column no better than the
-- k-th greedy choice. Deleting it costs no more than that grade, even
-- after multiplying the valuation by any natural number.
module Arithmetic.LocalMinorGrades where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; ≢-nonZero) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
import Data.Nat.Divisibility as D
open import Data.Fin.Base using (Fin; punchIn)
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -_; _+_; _-_; 0ℤ; _≤_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣ᵤ⇒∣; ∣⇒∣ᵤ)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (yes; no; Dec)
open import Finite.SumZ using (sumZ)
open import Finite.SumZOrder using (sumZ-mono)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
import NumberTheory.Valuation as V
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.PrimeLogLedger using (ord)
open import Arithmetic.WeightedMinorMatrixBridge using (vpD; vp-div)
open import Arithmetic.PrefixValuationBound using (wsum; wsum-punch; arith; module Descent)
open import Arithmetic.ScoredMinors using (module Optimize)
open import Arithmetic.GreedyGrades using (Grades)

-- The p-adic valuation data at the place p = q + 2 used by `Arithmetic.PrefixValuationBound`.
module Place (q : ℕ) where
  pw : ℕ → ℤ
  pw w = + (base q ^ w)

  mono : ∀ {i j} → i ≤ₙ j → pw i ∣ pw j
  mono le = ∣ᵤ⇒∣ (D.n≤o⇒m^n∣m^o (base q) le)

  divides : ∀ n → pw (ord q n) ∣ n
  divides n = ∣ᵤ⇒∣ (vp-div (base q) ∣ n ∣)

  maximal : ∀ {n w} → n ≢ 0ℤ → pw w ∣ n → w ≤ₙ ord q n
  maximal {n} {w} nz dv = go (∣ n ∣ N.≟ 0)
    where
    go : ∀ (d : Dec (∣ n ∣ ≡ 0)) → w ≤ₙ vpD q ∣ n ∣ d
    go (yes e) = ⊥-elim (nz (Z.∣i∣≡0⇒i≡0 e))
    go (no ne) = Equivalence.to (V.divides⇔ q (V.factorize q ∣ n ∣ {{≢-nonZero ne}}) w) (∣⇒∣ᵤ dv)

  unit : ord q (+ 1) ≡ 0
  unit with N.m^n≡1⇒n≡0∨m≡1 (base q) (ord q (+ 1)) (D.∣1⇒≡1 (vp-div (base q) 1))
  ... | inj₁ e = e
  ... | inj₂ ()

private
  cancel : ∀ a b g → a + b - g ≤ a → b ≤ g
  cancel a b g h = Z.i-j≤0⇒i≤j (Z.≤-trans (Z.≤-reflexive (eq a b g))
    (Z.≤-trans (Z.+-monoˡ-≤ (- a) h) (Z.≤-reflexive (Z.+-inverseʳ a))))
    where
    eq : ∀ a b g → b - g ≡ a + b - g - a
    eq = solve-∀

module Local {m n r : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (G : Grades A x r) (q t : ℕ) where
  private
    open Place q
    open Grades G
    open Descent pw (ord q) mono divides maximal A x using (drop-column)
    cost : ℤ → ℕ
    cost d = t * ord q d

    empty : - (+ cost (+ 1)) ≡ 0ℤ
    empty = cong (λ e → - (+ e)) (trans (cong (t *_) unit) (N.*-zeroʳ t))

  open Optimize A x (λ _ → 0ℤ) (λ _ → 0ℤ) G (λ _ _ d → - (+ cost d)) empty
    public using (grade; attained; dominates)

  bounded : ∀ k → k <ₙ r → grade k ≤ g k
  bounded k lt with attained (suc k) lt
  ... | I , J , nz , eq = cancel (sumZ k grade) (grade k) (g k)
    (Z.≤-trans reduce (dominates k (N.<⇒≤ lt) R C ne))
    where
    pick = threshold k lt I J nz
    j = proj₁ pick
    co = drop-column I J nz j
    R = proj₁ co
    C = λ b → J (punchIn j b)
    ne = proj₁ (proj₂ co)
    d = det (λ a b → A (I a) (J b))
    d′ = det (λ a b → A (R a) (C b))
    reduce : sumZ (suc k) grade - g k ≤ wsum (λ b → x (C b)) - + cost d′
    reduce = arith (sumZ (suc k) grade) (x (J j)) (wsum (λ b → x (C b))) (g k)
      (cost d′) (cost d) (proj₂ pick) (N.*-monoʳ-≤ t (proj₂ (proj₂ co)))
      (Z.≤-reflexive (trans (sym eq) (cong (_- + cost d) (wsum-punch (λ b → x (J b)) j))))

  prefix-upper : ∀ k → k ≤ₙ r → sumZ k grade ≤ sumZ k g
  prefix-upper k le = sumZ-mono k (λ j lt → bounded j (N.≤-trans lt le))

-- Taking the penalty to be zero proves global optimality.
global-upper : ∀ {m n r} (A : Matrix m n) (x : Fin n → ℤ) (G : Grades A x r) k → k ≤ₙ r →
  ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ 0ℤ →
  wsum (λ b → x (J b)) ≤ sumZ k (Grades.g G)
global-upper A x G k le I J ne = Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityʳ _)))
  (Z.≤-trans (dominates k le I J ne) (prefix-upper k le))
  where open Local A x G 0 0
