{-# OPTIONS --safe --without-K #-}
-- The Gram determinant of the column-increasing polytabloids is a positive integer.
--
-- For tableaux t₁, …, t_m as in `Arithmetic.SpechtLeading.PivotMatrix` let
--     G(s, u) = ⟨v_{t_s}, v_{t_u}⟩ = Σ_w v_{t_s}(w) v_{t_u}(w)      (`G`, the word-basis inner product)
-- be the Gram matrix of the polytabloids. G = BᵀB for the integer matrix B with columns v_{t_u}, whose rows
-- are indexed by the a^d words. The rows of B at the pivot words ρ_{t_s} form the pivot matrix, which has
-- determinant 1 (`PivotMatrix.det-X`). A nonzero m × m minor of B gives det BᵀB ≠ 0
-- (`Matrix.GramPositive.gram-det-nonzero`, Cauchy–Binet: det BᵀB is a sum of squared m × m minors),
-- and det BᵀB ≥ 0 (`gram-det-nonneg`). Hence
--     0 < det G                                            (`det-G-positive`).
-- Over ℚ this says the form is nondegenerate on the span of the v_{t_u}.
-- The hypothesis (tableaux listed in strictly increasing lex order of ρ) is as in `PivotMatrix`.
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SpechtGramNonzero where

open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Fin.Base using (Fin; _<_)
open import Data.Vec.Base using (Vec; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)

open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Matrix.GramProjector Z.+-*-commutativeRing using (gram; gram-det)
open import Matrix.GramPositive Z.+-*-commutativeRing using (rowsOf)
open import Matrix.GramPositiveInstances using (module ℤ-gram)
open import Tensor.WordBasis using (Word; Perm; inner; wix; wenum; wenum-wix)
open import Tensor.WordPermutation using (box-enum)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector
open import Arithmetic.SpechtLeading

module _ (a k m : ℕ) (ts : Fin m → Perm (size (rect a k)))
  (inc : ∀ i → ColumnIncreasing a k (ts i)) (srt : Sorted a k m ts) where

  open PivotMatrix a k m ts inc srt using (P; X; det-X)

  private
    d = size (rect a k)

  -- G(s, u) = ⟨v_{t_s}, v_{t_u}⟩.
  G : Matrix m m
  G s u = inner (v a k (ts s)) (v a k (ts u))

  -- B(w, u) = v_{t_u}(w), with the words enumerated by `wenum`.
  B : Matrix (a ^ d) m
  B l u = v a k (ts u) (wenum d l)

  G≡gram : ∀ s u → G s u ≡ gram B s u
  G≡gram s u = box-enum d (λ w → v a k (ts s) w ZB.* v a k (ts u) w)

  det-G : det G ≡ gram-det B
  det-G = det-cong {m} G≡gram

  -- The pivot rows of B.
  pivots : Vec (Fin (a ^ d)) m
  pivots = tabulate (λ s → wix (rho a k (ts s)))

  det-pivot-rows : det (λ s u → B (wix (rho a k (ts s))) u) ≡ + 1
  det-pivot-rows = trans (det-cong {m} (λ s u → cong (v a k (ts u)) (wenum-wix (rho a k (ts s)))))
    (trans (det-transpose X) det-X)

  det-rows : det (rowsOf B pivots) ≡ + 1
  det-rows = trans (det-cong {m} (λ s u → cong (λ i → B i u) (lookup∘tabulate (λ s → wix (rho a k (ts s))) s))) det-pivot-rows

  -- det G ≠ 0.
  det-G-nonzero : ¬ det G ≡ + 0
  det-G-nonzero z = ℤ-gram.gram-det-nonzero B pivots (λ e → 1≢0 (trans (sym det-rows) e)) (trans (sym det-G) z)
    where 1≢0 : ¬ + 1 ≡ + 0
          1≢0 ()

  -- 0 < det G.
  det-G-positive : + 0 ZB.< det G
  det-G-positive = Z.≤∧≢⇒< (subst (+ 0 ZB.≤_) (sym det-G) (ℤ-gram.gram-det-nonneg B)) (λ e → det-G-nonzero (sym e))
