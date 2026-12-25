{-# OPTIONS --safe --without-K #-}
-- Rank of a direct sum is at least the sum of the ranks.
--
-- Matrix level (`rank-diag-≤`): if a matrix M has rows fl x, fr x′ and columns gl y, gr y′ whose
-- four blocks are A, 0, 0, B, then M contains diag A B as a row and column selection, so
--   rank A + rank B ≤ rank M.
-- This uses `rank-diag` (Tensor.CutSpectrum) and `reindex-rank` (Tensor.CutFlattenProduct).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenSum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_; _+_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Matrix.BlockCat (CommutativeRing.semiring Field) using (fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; hcat)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import Tensor.CutFlattenProduct isField inverse nontrivial using (reindex-rank)
open import Tensor.CutSpectrum isField inverse nontrivial using (diag; rank-diag)

module _ {m n a b c d} (M : Matrix m n) (A : Matrix a b) (B : Matrix c d)
  (fl : Fin a → Fin m) (fr : Fin c → Fin m) (gl : Fin b → Fin n) (gr : Fin d → Fin n)
  (ll : ∀ x y → M (fl x) (gl y) ≡ A x y) (rr : ∀ x y → M (fr x) (gr y) ≡ B x y)
  (lr : ∀ x y → M (fl x) (gr y) ≡ 𝟘) (rl : ∀ x y → M (fr x) (gl y) ≡ 𝟘) where

  private
    f : Fin (a + c) → Fin m
    f i = [ fl , fr ]′ (splitAt a i)
    g : Fin (b + d) → Fin n
    g j = [ gl , gr ]′ (splitAt b j)
    f-l : ∀ x → f (x ↑ˡ c) ≡ fl x
    f-l x rewrite splitAt-↑ˡ a x c = refl
    f-r : ∀ x → f (a ↑ʳ x) ≡ fr x
    f-r x rewrite splitAt-↑ʳ a c x = refl
    g-l : ∀ y → g (y ↑ˡ d) ≡ gl y
    g-l y rewrite splitAt-↑ˡ b y d = refl
    g-r : ∀ y → g (b ↑ʳ y) ≡ gr y
    g-r y rewrite splitAt-↑ʳ b d y = refl

    T : Matrix a (b + d)
    T = hcat A (KR.O {a} {d})
    Bt : Matrix c (b + d)
    Bt = hcat (KR.O {c} {b}) B
    diag-ll : ∀ x y → diag A B (x ↑ˡ c) (y ↑ˡ d) ≡ A x y
    diag-ll x y = trans (vcat-↑ˡ T Bt x _) (hcat-↑ˡ A (KR.O {a} {d}) x y)
    diag-lr : ∀ x y → diag A B (x ↑ˡ c) (b ↑ʳ y) ≡ 𝟘
    diag-lr x y = trans (vcat-↑ˡ T Bt x _) (hcat-↑ʳ A (KR.O {a} {d}) x y)
    diag-rl : ∀ x y → diag A B (a ↑ʳ x) (y ↑ˡ d) ≡ 𝟘
    diag-rl x y = trans (vcat-↑ʳ T Bt x _) (hcat-↑ˡ (KR.O {c} {b}) B x y)
    diag-rr : ∀ x y → diag A B (a ↑ʳ x) (b ↑ʳ y) ≡ B x y
    diag-rr x y = trans (vcat-↑ʳ T Bt x _) (hcat-↑ʳ (KR.O {c} {b}) B x y)

    sel≈diag : (λ i j → M (f i) (g j)) ≈ diag A B
    sel≈diag = λ i j → fin-cases a c (λ i → M (f i) (g j) ≡ diag A B i j)
      (λ x → fin-cases b d (λ j → M (f (x ↑ˡ c)) (g j) ≡ diag A B (x ↑ˡ c) j)
        (λ y → trans (cong₂ M (f-l x) (g-l y)) (trans (ll x y) (sym (diag-ll x y))))
        (λ y → trans (cong₂ M (f-l x) (g-r y)) (trans (lr x y) (sym (diag-lr x y)))) j)
      (λ x → fin-cases b d (λ j → M (f (a ↑ʳ x)) (g j) ≡ diag A B (a ↑ʳ x) j)
        (λ y → trans (cong₂ M (f-r x) (g-l y)) (trans (rl x y) (sym (diag-rl x y))))
        (λ y → trans (cong₂ M (f-r x) (g-r y)) (trans (rr x y) (sym (diag-rr x y)))) j) i

  rank-diag-≤ : Solve.rank A + Solve.rank B ≤ Solve.rank M
  rank-diag-≤ = ≤-trans (≤-reflexive (sym (rank-diag A B)))
    (≤-trans (≤-reflexive (sym (rank-cong sel≈diag))) (reindex-rank f g M))
