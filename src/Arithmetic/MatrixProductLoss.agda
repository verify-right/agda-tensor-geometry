{-# OPTIONS --safe --without-K #-}
-- Evaluate the global, local and shifted profiles of the same integer
-- matrix. A bound on each nonzero determinant suffices. No optimizers,
-- profile inequalities, or compatible choices of rows are input.
-- Finite integer-grid counterpart of the loss estimate in
-- Gaussian.exists_gaussianRank_sum_loss_le, restricted to these scores.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AbcAndZeta/Model/Gaussian/ProductFormula/Rank.lean#L133
module Arithmetic.MatrixProductLoss where

open import Data.Nat.Base using (ℕ; suc; zero) renaming (_≤_ to _≤ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List)
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -_; _+_; _-_; _*_; _≤_; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_,_; _×_; ∃)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; subst; sym)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.GreedyGrades using (Grades; grades)
open import Arithmetic.ScoredMinors using (module Optimize)
open import Arithmetic.LocalMinorGrades using (module Local)
open import Arithmetic.PrimeLogLedger using (expense; ord; weight)
open import Arithmetic.PrimeProfileLoss using (minor-comparison; loss; credit)
open import Arithmetic.ProductLossTransfer using (value; module Family)
open import Arithmetic.SignedProfileGrid using (module Window)
open import Finite.SumZ using (sumZ)

module Response {m n r : ℕ} (A : Matrix m n) (x : Fin n → ℤ)
  (I₀ : Fin r → Fin m) (J₀ : Fin r → Fin n)
  (good : det (λ a b → A (I₀ a) (J₀ b)) ≢ 0ℤ)
  (h : Fin m → ℤ) (c : Fin n → ℤ) (L : ℕ) (qs : List ℕ) (t δ : ℕ) where

  private
    G = grades A x r I₀ J₀ good
    module Row = Optimize A x h c G (λ H _ _ → + δ * H) (Z.*-zeroʳ (+ δ))
    module Col = Optimize A x h c G (λ _ C _ → C) refl
    module P (q : ℕ) = Local A x G q t

  g b a : ℕ → ℤ
  g = Grades.g G
  b = Row.grade
  a = Col.grade

  local : ℕ → ℕ → ℤ
  local q = P.grade q

  private module All = Family r qs g b a local
  open All public using (width; base-in; row-in; col-in)

  -- The determinant budget need only hold through the requested size r.
  Budget : Set
  Budget = ∀ k → k ≤ₙ r → (I : Fin k → Fin m) (J : Fin k → Fin n) →
    let d = det (λ i j → A (I i) (J j)) in d ≢ 0ℤ →
    + expense L qs d ≤ wsum (λ i → h (I i)) + wsum (λ j → c (J j))

  abstract
    prefix : Budget → ∀ k → k ≤ₙ r →
      + δ * loss (weight L) qs (sumZ k g) (λ q → sumZ k (local q))
      ≤ credit t δ (sumZ k g) (sumZ k b) (sumZ k a)
    prefix budget k le = use (Grades.attain G k le)
      where
      Goal : ℤ → Set
      Goal z = + δ * loss (weight L) qs z (λ q → sumZ k (local q))
        ≤ credit t δ z (sumZ k b) (sumZ k a)

      use : (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) →
        det (λ i j → A (I i) (J j)) ≢ 0ℤ × wsum (λ j → x (J j)) ≡ sumZ k g) → Goal (sumZ k g)
      use (I , J , nz , eq) = subst Goal eq
        (minor-comparison L qs t δ (wsum (λ j → x (J j))) (sumZ k b) (sumZ k a)
          (λ q → sumZ k (local q)) (wsum (λ i → h (I i))) (wsum (λ j → c (J j)))
          (det (λ i j → A (I i) (J j))) (budget k le I J nz)
          (Row.dominates k le I J nz) (Col.dominates k le I J nz)
          (λ q → P.dominates q k le I J nz))

  module Sample (B d H : ℕ) where
    private
      v = value r (Window.F B d H)

    base row column : ℤ
    base = v g
    row = v b
    column = v a

    at-place : ℕ → ℤ
    at-place q = v (local q)

    estimate : Budget → width ≤ₙ H →
      + δ * loss (weight L) qs base at-place ≤ credit t δ base row column
    estimate budget le = All.geometric (weight L) t δ B d H le (Grades.desc G) (prefix budget)
