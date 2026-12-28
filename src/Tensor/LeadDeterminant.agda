{-# OPTIONS --safe --without-K #-}
-- Leading coefficients of determinants of polynomial matrices.
--
-- Over coefficient laws `Tensor.Coefficients.Laws` for a commutative ring R and a polynomial ring P (both rings),
-- `Lead h p a` says that the coefficients of p below h vanish and coefficient h is a. Results:
--   `neg`: Lead h p a → Lead h (−p) (−a);  `sgn-lead`, `ε-lead`: the determinant sign of P has Lead 0 equal to the sign
--   of R;  `term-lead`: a product of d entries with Lead h has Lead (h·d);  `det-lead`: if every entry of a d × d
--   polynomial matrix has Lead h, its determinant has Lead (h·d) equal to the determinant of the coefficient-h matrix.
-- Used for the border flattening bound (`Tensor.BorderFlattening`).
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
import Matrix.Determinant.Sign
import Matrix.Determinant
module Tensor.LeadDeterminant {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P)) where

open CommutativeRing R hiding (zero)
private module S = CommutativeRing P
open Tensor.Coefficients (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P)
open Laws L
open Leading L
open import Algebra.WordSum as WordSum using (IsWordSum)
import Relation.Binary.PropositionalEquality as P≡
open import Data.Nat.Base as N using (ℕ; zero; suc; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Algebra.Properties.Ring ring using (-‿involutive; -0#≈0#) renaming (-‿distribˡ-* to neg-distribˡ)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (inverseʳ-unique)

-- Coefficients of a negation.
neg-coeff : ∀ p i → coeff (S.- p) i ≈ - coeff p i
neg-coeff p i = inverseʳ-unique (coeff p i) (coeff (S.- p) i)
  (trans (sym (plus p (S.- p) i)) (trans (respect (S.-‿inverseʳ p) i) (nil i)))

neg : ∀ {h p a} → Lead h p a → Lead h (S.- p) (- a)
neg {h} {p} (z , x) = (λ i lt → trans (neg-coeff p i) (trans (-‿cong (z i lt)) -0#≈0#)) , trans (neg-coeff p h) (-‿cong x)

one : Lead 0 S.1# 1#
one = (λ i ()) , unit

zero-lead : ∀ {h} → Lead h S.0# 0#
zero-lead {h} = (λ i _ → nil i) , nil h

-- The sign: Lead 0 of sgn, Pr and ε over P equals the corresponding value over R.
private
  module SR = Matrix.Determinant.Sign R
  module SP = Matrix.Determinant.Sign P
  open import Data.Fin.Properties using (<-cmp)
  open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
  open import Data.Vec.Base using (Vec; []; _∷_; tabulate)

sgn-lead : ∀ {m} (a b : Fin m) → Lead 0 (SP.sgn a b) (SR.sgn a b)
sgn-lead a b with <-cmp a b
... | tri< _ _ _ = one
... | tri≈ _ _ _ = zero-lead
... | tri> _ _ _ = neg one

Pr-lead : ∀ {m d} (a : Fin m) (v : Vec (Fin m) d) → Lead 0 (SP.Pr a v) (SR.Pr a v)
Pr-lead a [] = one
Pr-lead a (b ∷ v) = times (sgn-lead a b) (Pr-lead a v)

ε-lead : ∀ {m d} (v : Vec (Fin m) d) → Lead 0 (SP.ε v) (SR.ε v)
ε-lead [] = one
ε-lead (a ∷ v) = times (Pr-lead a v) (ε-lead v)

-- Products over a word and determinants.
private
  module DR = Matrix.Determinant R
  module DP = Matrix.Determinant P

term-lead : ∀ {h m d} (f : Fin d → Fin m → S.Carrier) (g : Fin d → Fin m → Carrier) → (∀ i a → Lead h (f i a) (g i a)) →
  ∀ σ → Lead (d N.* h) (DP.term (tabulate f) σ) (DR.term (tabulate g) σ)
term-lead {d = zero} f g e [] = one
term-lead {d = suc d} f g e (a ∷ σ) = times (e Data.Fin.Base.zero a) (term-lead (λ i → f (Data.Fin.Base.suc i)) (λ i → g (Data.Fin.Base.suc i)) (λ i → e (Data.Fin.Base.suc i)) σ)

box-lead : ∀ {h m d} (F : Vec (Fin m) d → S.Carrier) (G : Vec (Fin m) d → Carrier) → (∀ σ → Lead h (F σ) (G σ)) →
  Lead h (DP.box F) (DR.box G)
box-lead {h} {m} {d} F G = WordSum.related (P≡.setoid S.Carrier) (P≡.setoid Carrier) rules-P rules-R
  (Lead h) (λ { P≡.refl P≡.refl l → l }) (λ _ → total _ _) d
  where
  rules-P : IsWordSum (P≡.setoid S.Carrier) [] (_∷_ {A = Fin m}) _ (λ d → DP.box {d = d})
  rules-P = record { at-nil = λ _ → P≡.refl ; at-cons = λ _ _ → P≡.refl }
  rules-R : IsWordSum (P≡.setoid Carrier) [] (_∷_ {A = Fin m}) _ (λ d → DR.box {d = d})
  rules-R = record { at-nil = λ _ → P≡.refl ; at-cons = λ _ _ → P≡.refl }

det-lead : ∀ {h d} (A : Fin d → Fin d → S.Carrier) (B : Fin d → Fin d → Carrier) → (∀ i j → Lead h (A i j) (B i j)) →
  Lead (d N.* h) (DP.det A) (DR.det B)
det-lead A B e = box-lead _ _ (λ σ → times (ε-lead σ) (term-lead A B e σ))
