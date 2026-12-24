{-# OPTIONS --safe --without-K #-}
-- Rank of a Kronecker product of cuts: for tensors S, S′ over a field,
--   rank (flatten S) * rank (flatten S′) ≤ r   whenever  Factor r (kronCut zl zr S S′).
-- Proof: flatten S ⊗ flatten S′ (Kronecker product of matrices) is a
-- row/column selection of flatten (kronCut …), and selection does not
-- increase rank; `kronecker-rank` gives rank (A ⊗ B) = rank A * rank B.
-- Source: `PaperLib.TensorArray.flatteningRank_kroneckerMul`
--   (google-deepmind/formal-papers, PaperLib/LinearAlgebra/Tensor/TensorArray.lean:1423)
--   and `flattening_product_rank` (openai_math, TensorFlattening.lean:82), lower bound.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenProduct {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_) renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (rank-productˡ)
import LinearAlgebra.KroneckerRank isField inverse nontrivial as KRk
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.Legwise using (Zip)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) using (Tensor; Index)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld) using (Factor)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Fld) using (kronCut; cat)
open import Tensor.CutLowerBoundProduct isField inverse nontrivial using (pairIx; kron-pair)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤)
open CommutativeRing Fld using (_*_)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Fld) as KR

-- Selecting rows and columns does not increase rank.
reindex-rank : ∀ {m n a b} (f : Fin a → Fin m) (g : Fin b → Fin n) (M : Matrix m n) →
  Solve.rank (λ i j → M (f i) (g j)) ≤ Solve.rank M
reindex-rank {m} {n} {a} {b} f g M =
  ≤-trans (≤-trans (≤-reflexive (rank-cong eq)) (Product.rank-productʳ N C)) (rank-productˡ Sel M)
  where
  Sel : Matrix a m
  Sel i k = Id m (f i) k
  C : Matrix n b
  C j l = Id n j (g l)
  N : Matrix a n
  N = Sel ∙ M
  eq : (λ i j → M (f i) (g j)) ≈ (N ∙ C)
  eq i l = sym (trans (dot-col (N i) (g l)) (dot-row (f i) (λ k → M k (g l))))

module _ {ds es ds′ es′ fs gs}
  (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  (S : Tensor (ds ++ es)) (S′ : Tensor (ds′ ++ es′)) where

  private
    A = flatten {ds} {es} S
    B = flatten {ds′} {es′} S′
    K = flatten {fs} {gs} (kronCut zl zr S S′)

    σ : Fin (size ds) × Fin (size ds′) → Fin (size fs)
    σ (i , k) = ix fs (pairIx zl (enum ds i) (enum ds′ k))
    τ : Fin (size es) × Fin (size es′) → Fin (size gs)
    τ (j , l) = ix gs (pairIx zr (enum es j) (enum es′ l))

    entry-eq : ∀ p r → K (σ p) (τ r) ≡ KR.pair {size ds} {size es} {size ds′} {size es′} A B p r
    entry-eq (i , k) (j , l) =
      trans (cong (kronCut zl zr S S′)
              (cong₂ (cat {fs} {gs}) (enum-ix fs _) (enum-ix gs _)))
            (kron-pair zl zr S S′ (enum ds i) (enum es j) (enum ds′ k) (enum es′ l))

    f : Fin (size ds ×ₙ size ds′) → Fin (size fs)
    f x = σ (remQuot (size ds′) x)
    g : Fin (size es ×ₙ size es′) → Fin (size gs)
    g y = τ (remQuot (size es′) y)

  -- rank A * rank B ≤ rank K
  rank-flatten-kronCut : Solve.rank A ×ₙ Solve.rank B ≤ Solve.rank K
  rank-flatten-kronCut =
    ≤-trans (≤-reflexive (sym (KRk.kronecker-rank A B)))
      (≤-trans (≤-reflexive (rank-cong (λ x y → sym (entry-eq (remQuot (size ds′) x) (remQuot (size es′) y)))))
        (reindex-rank f g K))

  -- the product rank law, stated through factorizations
  rank-product-≤ : ∀ {r} → Factor {fs} {gs} r (kronCut zl zr S S′) →
    Solve.rank A ×ₙ Solve.rank B ≤ r
  rank-product-≤ F = ≤-trans rank-flatten-kronCut (rank-flatten-≤ F)
