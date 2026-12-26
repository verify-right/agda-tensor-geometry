{-# OPTIONS --safe --without-K #-}
-- Column-antisymmetrised tensors for a tableau given by its column heights h₁, …, h_k.
--
-- For a Young diagram with columns of heights h₁, …, h_k (n = Σ hᵢ boxes) read column by column, the
-- word w ∈ {1..a}^n splits into blocks u₁ ++ … ++ u_k with |uᵢ| = hᵢ. The column-read Specht vector in
-- the column-antisymmetrised form (Σ_{σ ∈ C_t} sgn(σ) σ·w_t) has the word-basis coefficients
--     v_h(w) = ε(u₁) ⋯ ε(u_k)                         (`column-vector`),
-- where ε is the alternating sign of `Matrix.Determinant.Sign` (0 on words with a repeated letter).
-- For a tableau t obtained from the column-read one by a permutation p of the positions, the vector is
-- v_h(p·w) (`tableau-vector`).
-- Results (alphabet size a, heights arbitrary, possibly unequal):
--   * `norm-column-vector`: ‖v_h‖² = ∏ᵢ a(a−1)⋯(a−hᵢ+1)  (`ffprod`; zero when some hᵢ > a);
--   * `norm-tableau-vector`: the same for every tableau, by invariance of the word sum under position
--     permutations (`Tensor.WordPermutation.box-act`).
-- With all hᵢ = a the product is (a!)^k, and `Tensor.DeterminantTensorPower` gives covariance
-- g^{⊗ka} v = det(g)^k v. Covariance for unequal heights (g acting on ℤ^a with hᵢ < a) is not stated here.
-- Source: Specht vectors in Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Tensor.SpechtColumns where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec; take; drop; _++_)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; box-scale)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:*_)
open import Tensor.WordBasis using (Word; inner; Perm; act)
open import Tensor.WordPermutation using (inner-act)
open import Tensor.DeterminantTensor using (ff; box-ε²)
open import Tensor.DeterminantTensorPower using (box-++; take-++; drop-++; split)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

Shape : Set
Shape = List ℕ

size : Shape → ℕ
size [] = 0
size (h ∷ hs) = h + size hs

column-vector : ∀ a (hs : Shape) → Word a (size hs) → ℤ
column-vector a [] w = + 1
column-vector a (h ∷ hs) w = ε (take h w) ⊗ column-vector a hs (drop h w)

-- v_t(w) = v_h(p·w)
tableau-vector : ∀ a (hs : Shape) → Perm (size hs) → Word a (size hs) → ℤ
tableau-vector a hs p w = column-vector a hs (act p w)

ffprod : ℕ → Shape → ℤ
ffprod a [] = + 1
ffprod a (h ∷ hs) = ff a h ⊗ ffprod a hs

column-vector-++ : ∀ a h hs (u : Word a h) (v : Word a (size hs)) →
  column-vector a (h ∷ hs) (u ++ v) ≡ ε u ⊗ column-vector a hs v
column-vector-++ a h hs u v = cong₂ _⊗_ (cong ε (take-++ h u v)) (cong (column-vector a hs) (drop-++ h u v))

norm-column-vector : ∀ a hs → inner (column-vector a hs) (column-vector a hs) ≡ ffprod a hs
norm-column-vector a [] = refl
norm-column-vector a (h ∷ hs) =
  trans (box-++ h (λ w → column-vector a (h ∷ hs) w ⊗ column-vector a (h ∷ hs) w))
  (trans (box-cong {d = h} (λ u → box-cong {d = size hs} (λ v → step u v)))
  (trans (box-cong {d = h} (λ u → box-scale {d = size hs} (ε u ⊗ ε u) (λ v → column-vector a hs v ⊗ column-vector a hs v)))
  (trans (box-cong {d = h} (λ u → Z.*-comm (ε u ⊗ ε u) _))
  (trans (box-scale {d = h} (inner (column-vector a hs) (column-vector a hs)) (λ u → ε u ⊗ ε u))
    (trans (cong₂ _⊗_ (norm-column-vector a hs) (box-ε² a h)) (Z.*-comm (ffprod a hs) (ff a h)))))))
  where
  step : ∀ u v → column-vector a (h ∷ hs) (u ++ v) ⊗ column-vector a (h ∷ hs) (u ++ v)
                 ≡ (ε u ⊗ ε u) ⊗ (column-vector a hs v ⊗ column-vector a hs v)
  step u v = trans (cong₂ _⊗_ (column-vector-++ a h hs u v) (column-vector-++ a h hs u v))
    (solve 2 (λ e f → (e :* f) :* (e :* f) := (e :* e) :* (f :* f)) refl (ε u) (column-vector a hs v))

norm-tableau-vector : ∀ a hs (p : Perm (size hs)) → inner (tableau-vector a hs p) (tableau-vector a hs p) ≡ ffprod a hs
norm-tableau-vector a hs p =
  trans (inner-act p (column-vector a hs) (column-vector a hs)) (norm-column-vector a hs)
