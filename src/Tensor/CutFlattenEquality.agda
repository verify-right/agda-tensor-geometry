{-# OPTIONS --safe --without-K #-}
-- Flattening rank is multiplicative on Kronecker products of cuts over a field:
--   rank (flatten (kronCut zl zr S S′)) ≡ rank (flatten S) * rank (flatten S′).
-- ≥ : `rank-flatten-kronCut` (Tensor.CutFlattenProduct) applied to the
--     optimal factorization `factor-flatten` of the product.
-- ≤ : `factor-kronCut` multiplies the optimal factorizations of S and S′;
--     `rank-flatten-≤` bounds the flattening rank by any factorization.
-- Source: `PaperLib.TensorArray.flatteningRank_kroneckerMul`
--   (google-deepmind/formal-papers, PaperLib/LinearAlgebra/Tensor/TensorArray.lean:1423)
--   and `flattening_product_rank` (openai_math, TensorFlattening.lean:82).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenEquality {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using () renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (≤-antisym)
open import Data.List.Base using (_++_)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import Tensor.IndexFin using (size)
open import Tensor.Legwise using (Zip)
private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) using (Tensor)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Fld) using (kronCut; factor-kronCut)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤; factor-flatten)
open import Tensor.CutFlattenProduct isField inverse nontrivial using (rank-flatten-kronCut)

module _ {ds es ds′ es′ fs gs}
  (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  (S : Tensor (ds ++ es)) (S′ : Tensor (ds′ ++ es′)) where

  rank-flatten-kronCut-≡ :
    Solve.rank (flatten {fs} {gs} (kronCut zl zr S S′))
      ≡ Solve.rank (flatten {ds} {es} S) ×ₙ Solve.rank (flatten {ds′} {es′} S′)
  rank-flatten-kronCut-≡ = ≤-antisym
    (rank-flatten-≤ (factor-kronCut zl zr (factor-flatten S) (factor-flatten S′)))
    (rank-flatten-kronCut zl zr S S′)
