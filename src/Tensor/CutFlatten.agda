{-# OPTIONS --safe --without-K #-}
-- Flattening a tensor across a cut into a matrix, and the link between
-- cut factorizations `Factor r S` and matrix rank.
--
-- `flatten S` is the size ds × size es matrix S(i, j) obtained by
-- enumerating each side with `Tensor.IndexFin`.  Over a field:
--   * `rank-flatten-≤`  : Factor r S → rank (flatten S) ≤ r, since
--                         flatten S = (L_k(i)) · (R_k(j)) factors through Fin r;
--   * `factor-flatten`  : Factor (rank (flatten S)) S, from the row-basis
--                         factorization A = (A·S₀)·R of `LinearAlgebra.RowBasis`.
-- So the least r with `Factor r S` is the matrix rank of the flattening.
-- Source: `PaperLib.TensorArray.flatteningRank_kroneckerMul`
--   (google-deepmind/formal-papers, PaperLib/LinearAlgebra/Tensor/TensorArray.lean:1423)
--   and `flattening_product_rank` (openai_math, TensorFlattening.lean:82), where
--   the flattening rank is defined as the matrix rank of this reshaping.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlatten {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Fld) using (sum-cong-≋)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) using (Tensor; Index)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld) using (Factor; factor; left; right; equal)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Fld) using (cat; uncat; ⊗-cat; ⊗-uncat)
open import Tensor.Product (CommutativeRing.commutativeSemiring Fld) using (⊗)
open CommutativeRing Fld using (_*_)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) using (sum)

flatten : ∀ {ds es} → Tensor (ds ++ es) → Matrix (size ds) (size es)
flatten {ds} {es} S i j = S (cat (enum ds i) (enum es j))

cat-uncat : ∀ {ds es} (x : Index (ds ++ es)) →
  cat {ds} {es} (proj₁ (uncat {ds} x)) (proj₂ (uncat {ds} x)) ≡ x
cat-uncat {[]} x = refl
cat-uncat {d ∷ ds} (i , is) = cong (i ,_) (cat-uncat {ds} is)

-- Upper bound: a cut factorization with r terms factors the flattening through Fin r.
leftM : ∀ {ds es r} {S : Tensor (ds ++ es)} → Factor {ds} {es} r S → Matrix (size ds) r
leftM {ds} F i k = left F k (enum ds i)

rightM : ∀ {ds es r} {S : Tensor (ds ++ es)} → Factor {ds} {es} r S → Matrix r (size es)
rightM {es = es} F k j = right F k (enum es j)

flatten-factor : ∀ {ds es r} {S : Tensor (ds ++ es)} (F : Factor {ds} {es} r S) →
  flatten {ds} {es} S ≈ (leftM F ∙ rightM F)
flatten-factor {ds} {es} {r} F i j =
  trans (equal F (cat (enum ds i) (enum es j)))
        (sum-cong-≋ {r} (λ k → ⊗-cat {ds} {es} (left F k) (right F k) (enum ds i) (enum es j)))

rank-flatten-≤ : ∀ {ds es r} {S : Tensor (ds ++ es)} → Factor {ds} {es} r S →
  Solve.rank (flatten {ds} {es} S) ≤ r
rank-flatten-≤ {ds} {es} {r} F =
  subst (_≤ r) (sym (rank-cong (flatten-factor F))) (rank-through (leftM F) (rightM F))

-- Existence: the row-basis factorization of the flattening is a cut factorization.
module Exist {ds es : List ℕ} (S : Tensor (ds ++ es)) where
  module Fa = Factorization (flatten {ds} {es} S)

  fact : Factor {ds} {es} Fa.r S
  fact = factor (λ k a → Fa.F (ix ds a) k) (λ k b → Fa.R k (ix es b)) eq
    where
    S-enum : ∀ a b → S (cat a b) ≡ S (cat (enum ds (ix ds a)) (enum es (ix es b)))
    S-enum a b = cong S (cong₂ cat (sym (enum-ix ds a)) (sym (enum-ix es b)))

    eq : ∀ x → S x ≡ sum {Fa.r} (λ k → ⊗ {ds} {es} (λ a → Fa.F (ix ds a) k) (λ b → Fa.R k (ix es b)) x)
    eq x = trans (cong S (sym (cat-uncat {ds} {es} x)))
      (trans (S-enum (proj₁ (uncat {ds} x)) (proj₂ (uncat {ds} x)))
        (trans (Fa.factor (ix ds (proj₁ (uncat {ds} x))) (ix es (proj₂ (uncat {ds} x))))
               (sum-cong-≋ {Fa.r} (λ k → sym (⊗-uncat {ds} {es} (λ a → Fa.F (ix ds a) k) (λ b → Fa.R k (ix es b)) x)))))

factor-flatten : ∀ {ds es} (S : Tensor (ds ++ es)) →
  Factor {ds} {es} (Solve.rank (flatten {ds} {es} S)) S
factor-flatten {ds} {es} S = subst (λ r → Factor {ds} {es} r S) (E.Fa.rank-r) E.fact
  where module E = Exist {ds} {es} S
