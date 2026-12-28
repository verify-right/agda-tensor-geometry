{-# OPTIONS --safe --without-K #-}
-- Block reindexing: the flattening across any cut `ds | ls ++ [b]` is the block row [M₀ … M_{n-1}] of the b-leg slices
-- of a three-leg tensor, so the greedy pivot theory of Arithmetic.GreedyRankCut applies to every such cut.
--
-- Setting. 𝔽_q finite field, T : ds ++ (ls ++ [b]) with the legs `ds` (the cut side I, a = size ds), `ls` (L, n = size ls) and
-- one distinguished leg `b` (k₀).  `regroup T : a · b · n` is T with ds and ls grouped:
--   regroup T (x , y , l , tt) = T (enum ds x ++ enum ls l ++ (y , tt)),
-- and `block T l : Matrix a b` is its l-th b-slice, the k₀-flattening of the slice of T at the L-index l.
--   * `rank-flatten-regroup`  rank (flatten T) ≡ rank (flat (regroup T)):  both matrices have the same set of columns.
--   * `rank-flatten-sum`      R_I(T) = rank (flatten T) ≡ Σ_{l : Fin n} rk (regroup T) l   (the increments rᵢ).
--   * `rank-prefix-increment` rank [M₀ … Mₗ] ≡ rank [M₀ … Mₗ₋₁] + rk l (GreedyRankCut.rank-increment, for the blocks of T).
--   * `rk≤rank-block`         rᵢ ≤ rank Mᵢ.
--   * `supp-sum≤rank`         c₊ = #{i | rᵢ ≠ 0} ≤ R_I(T).
-- Only the three-leg theory is reused; the interleaving of legs I, L, k₀ in a general tensor is a separate regrouping.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.GreedyRankBlocks {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (toℕ; combine; remQuot; inject≤)
open import Data.Fin.Relation.Unary.Top using (View; ‵fromℕ; ‵inj₁; view)
open import Function.Bundles using (module Equivalence)
import Data.Fin.Base as Fin
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does; ¬?)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
import Data.Fin.Properties as FinP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz

open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-same-kernel)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-stack)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; rank-transpose)
open import Tensor.RankPermutation isField inverse nontrivial using (dot-rowcong)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; cat-uncat)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Field) using (cat; uncat)
open import Arithmetic.PairwiseFromRank Field _≟_ inv′ using (col)
open import Arithmetic.RankSeparation Field _≟_ inv′ using (dot)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (rk)
open import Arithmetic.PairwiseCount using (supp)
open import Arithmetic.GreedyRankBridge isField inverse nontrivial using (flat; rank-flat; flat-kernel; kernel-flat)
open import Arithmetic.GreedyRankCut isField inverse nontrivial using (cutT; rank-increment)

------------------------------------------------------------------------
-- #{i | rᵢ ≠ 0} ≤ Σ rᵢ

private
  supp≤ : ∀ n → (if does (¬? (n ≟ℕ 0)) then 1 else 0) ≤ n
  supp≤ ℕ.zero = ℕ.z≤n
  supp≤ (ℕ.suc n) = ℕ.s≤s ℕ.z≤n

  supp-sum≤sum : ∀ {n} (r : Fin n → ℕ) → Σℕ (supp r) ≤ Σℕ r
  supp-sum≤sum {ℕ.zero} r = ℕ.z≤n
  supp-sum≤sum {ℕ.suc n} r = ℕP.+-mono-≤ (supp≤ (r Fin.zero)) (supp-sum≤sum (λ i → r (Fin.suc i)))

------------------------------------------------------------------------
-- rᵢ ≤ rank Mᵢ for the slices of a three-leg tensor

module _ {d₁ d₂ d₃ : ℕ} (U : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (s : Fin d₃) where
  private
    m = toℕ s
    p₁ : ℕ.suc m ≤ d₃
    p₁ = FinP.toℕ<n s
    p₀ : m ≤ d₃
    p₀ = ℕP.<⇒≤ p₁
    F₀ : Matrix (m ℕ.* d₂) d₁
    F₀ = flat (cutT p₀ U)
    B : Matrix d₂ d₁
    B y x = U (x , y , s , tt)

    inj : ∀ (k : Fin m) → inject≤ (Fin.inject₁ k) p₁ ≡ inject≤ k p₀
    inj k = FinP.toℕ-injective (trans (FinP.toℕ-inject≤ (Fin.inject₁ k) p₁) (trans (FinP.toℕ-inject₁ k) (sym (FinP.toℕ-inject≤ k p₀))))
    last : inject≤ (Fin.fromℕ m) p₁ ≡ s
    last = FinP.toℕ-injective (trans (FinP.toℕ-inject≤ (Fin.fromℕ m) p₁) (FinP.toℕ-fromℕ m))

    cols-at : ∀ φ → Kernel F₀ φ → Kernel B φ → ∀ {l′ : Fin (ℕ.suc m)} → View l′ → ∀ y →
              dot φ (col U (inject≤ l′ p₁) y) ≡ 𝟘
    cols-at φ ku kv ‵fromℕ y = subst (λ t → dot φ (col U t y) ≡ 𝟘) (sym last) (kv y)
    cols-at φ ku kv (‵inj₁ {i = i} _) y = subst (λ t → dot φ (col U t y) ≡ 𝟘) (sym (inj i)) (flat-kernel (cutT p₀ U) ku i y)

    stack-incl : ∀ φ → Kernel (vcat F₀ B) φ → Kernel (flat (cutT p₁ U)) φ
    stack-incl φ k = kernel-flat (cutT p₁ U) (λ l y → cols-at φ (proj₁ (Equivalence.to (stack-kernel F₀ B φ) k))
                                                  (proj₂ (Equivalence.to (stack-kernel F₀ B φ) k)) (view l) y)

    rank-prefix≤ : Solve.rank (flat (cutT p₁ U)) ≤ Solve.rank F₀ ℕ.+ Solve.rank B
    rank-prefix≤ = ℕP.≤-trans rank≤stack (rank-stack F₀ B)
      where
      rank≤stack : Solve.rank (flat (cutT p₁ U)) ≤ Solve.rank (vcat F₀ B)
      rank≤stack = ℕP.+-cancelʳ-≤ (Solve.nullity (vcat F₀ B)) _ _
        (ℕP.≤-trans (ℕP.+-monoʳ-≤ (Solve.rank (flat (cutT p₁ U))) (nullity-mono (vcat F₀ B) (flat (cutT p₁ U)) stack-incl))
                    (ℕP.≤-reflexive (trans (Solve.rank-nullity (flat (cutT p₁ U))) (sym (Solve.rank-nullity (vcat F₀ B))))))

  -- rᵢ = rank [M₀ … Mᵢ] − rank [M₀ … Mᵢ₋₁] ≤ rank Mᵢ.
  rk≤rank-slice : rk U s ≤ Solve.rank (λ x y → U (x , y , s , tt))
  rk≤rank-slice = ℕP.+-cancelˡ-≤ (Solve.rank F₀) _ _
    (ℕP.≤-trans (ℕP.≤-reflexive (sym (rank-increment U s)))
      (ℕP.≤-trans rank-prefix≤ (ℕP.+-monoʳ-≤ (Solve.rank F₀) (ℕP.≤-reflexive (rank-transpose (λ x y → U (x , y , s , tt)))))))

------------------------------------------------------------------------
-- Grouping the legs

module _ {ds ls : List ℕ} {b : ℕ} where

  regroup : Tensor (ds ++ (ls ++ (b ∷ []))) → Tensor (size ds ∷ b ∷ size ls ∷ [])
  regroup T (x , y , l , tt) = T (cat (enum ds x) (cat (enum ls l) (y , tt)))

  -- The l-th block: the k₀-flattening of the slice of T at the L-index l.
  block : Tensor (ds ++ (ls ++ (b ∷ []))) → Fin (size ls) → Matrix (size ds) b
  block T l x y = regroup T (x , y , l , tt)

  flat-combine : ∀ {d₁ d₂ d₃} (U : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) l y → flat U (combine l y) ≡ col U l y
  flat-combine {d₂ = d₂} {d₃} U l y =
    cong (λ p → col U (proj₁ p) (proj₂ p)) (FinP.remQuot-combine {d₃} {d₂} l y)

  -- Every column of the flattening is a column of the regrouped tensor, and conversely.
  rank-flatten-regroup : (T : Tensor (ds ++ (ls ++ (b ∷ [])))) →
    Solve.rank (flatten {ds} {ls ++ (b ∷ [])} T) ≡ Solve.rank (flat (regroup T))
  rank-flatten-regroup T = trans (sym (rank-transpose (flatten {ds} {ls ++ (b ∷ [])} T)))
    (rank-same-kernel ((flatten {ds} {ls ++ (b ∷ [])} T) ᵀ) (flat (regroup T)) fwd bwd)
    where
    es = ls ++ (b ∷ [])
    P = (flatten {ds} {es} T) ᵀ

    row-eq : ∀ j l y → enum es j ≡ cat (enum ls l) (y , tt) → ∀ x → P j x ≡ col (regroup T) l y x
    row-eq j l y e x = cong (λ z → T (cat (enum ds x) z)) e

    fwd : ∀ φ → Kernel P φ → Kernel (flat (regroup T)) φ
    fwd φ k r = trans (dot-rowcong (flat (regroup T) r) (P j) φ (λ x → sym (trans (trans (row-eq j l y e x) (cong (λ v → v x) (sym (flat-combine (regroup T) l y)))) (r≡ x)))) (k j)
      where
      l = proj₁ (remQuot {size ls} b r)
      y = proj₂ (remQuot {size ls} b r)
      j = ix es (cat (enum ls l) (y , tt))
      e : enum es j ≡ cat (enum ls l) (y , tt)
      e = enum-ix es (cat (enum ls l) (y , tt))
      r≡ : ∀ x → flat (regroup T) (combine l y) x ≡ flat (regroup T) r x
      r≡ x = cong (λ z → flat (regroup T) z x) (FinP.combine-remQuot {size ls} b r)

    bwd : ∀ φ → Kernel (flat (regroup T)) φ → Kernel P φ
    bwd φ k j = trans (dot-rowcong (P j) (flat (regroup T) (combine l y)) φ
                        (λ x → trans (row-eq j l y e x) (cong (λ v → v x) (sym (flat-combine (regroup T) l y)))))
                      (k (combine l y))
      where
      u = uncat {ls} {b ∷ []} (enum es j)
      l = ix ls (proj₁ u)
      y = proj₁ (proj₂ u)
      e : enum es j ≡ cat (enum ls l) (y , tt)
      e = trans (sym (cat-uncat {ls} {b ∷ []} (enum es j)))
                (cong (λ z → cat z (y , tt)) (sym (enum-ix ls (proj₁ u))))

  -- R_I(T) is the sum of the rank increments rᵢ = rk (regroup T) i.
  rank-flatten-sum : (T : Tensor (ds ++ (ls ++ (b ∷ [])))) →
    Solve.rank (flatten {ds} {ls ++ (b ∷ [])} T) ≡ Σℕ (rk (regroup T))
  rank-flatten-sum T = trans (rank-flatten-regroup T) (rank-flat (regroup T))

  -- rᵢ is the increase of the rank of the block row [M₀ … Mᵢ] over [M₀ … Mᵢ₋₁].
  rank-prefix-increment : (T : Tensor (ds ++ (ls ++ (b ∷ [])))) (s : Fin (size ls)) →
    Solve.rank (flat (cutT (FinP.toℕ<n s) (regroup T))) ≡
    Solve.rank (flat (cutT (ℕP.<⇒≤ (FinP.toℕ<n s)) (regroup T))) ℕ.+ rk (regroup T) s
  rank-prefix-increment T = rank-increment (regroup T)

  -- c₊ = #{i | rᵢ ≠ 0} ≤ R_I(T).
  supp-sum≤rank : (T : Tensor (ds ++ (ls ++ (b ∷ [])))) →
    Σℕ (supp (rk (regroup T))) ≤ Solve.rank (flatten {ds} {ls ++ (b ∷ [])} T)
  supp-sum≤rank T = ℕP.≤-trans (supp-sum≤sum (rk (regroup T))) (ℕP.≤-reflexive (sym (rank-flatten-sum T)))

  -- rᵢ ≤ rank Mᵢ, where Mᵢ is the k₀-flattening of the slice at the L-index i.
  rk≤rank-block : (T : Tensor (ds ++ (ls ++ (b ∷ [])))) (l : Fin (size ls)) →
    rk (regroup T) l ≤ Solve.rank (block T l)
  rk≤rank-block T l = rk≤rank-slice (regroup T) l
