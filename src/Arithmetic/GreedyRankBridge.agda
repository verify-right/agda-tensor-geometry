{-# OPTIONS --safe --without-K #-}
-- The number of greedy pivots equals the rank of the flattening, over a finite field.
--
-- Setting. 𝔽_q is a finite field as in LinearAlgebra.Elimination, T : d₁ · d₂ · d₃ a three-leg tensor over it, and
-- `rk T i` the greedy pivot count of slice i (Arithmetic.PairwiseFill). `flat T` is the (d₃·d₂) × d₁ matrix whose rows
-- are all columns col T i y.
-- Result (`rank-flat`). Σᵢ rk T i = rank (flat T) (`Solve.rank` of LinearAlgebra.Elimination). The per-slice statement
-- rk T i = rank[M₀ … Mᵢ] − rank[M₀ … Mᵢ₋₁] is not proved: it needs `rank-flat` for the tensor cut to its first i + 1
-- slices, which changes d₃ and with it `Earlier`.
-- Proof. Arithmetic.GreedyRank gives a list `kept` of columns with a staircase of separating functionals, with
-- length Σ rk, and with the same vanishing functionals as all columns. Equal kernels give equal ranks
-- (LinearAlgebra.RankPreimage.rank-same-kernel), so rank (flat T) = rank (mat kept). Then rank (mat kept) ≤ length kept
-- (rows), and ≥ by the staircase: with functionals φ_k, the matrix Δ_{ik} = φ_k(v_i) is triangular with nonzero diagonal,
-- so it has a left inverse (Arithmetic.TriangularLeftInverse), n = rank I ≤ rank Δ ≤ rank (mat kept)
-- (LinearAlgebra.RankMono.rank-product, LinearAlgebra.ImageCount.Product.rank-productʳ). No basis exchange is used: the
-- uniqueness of dimension is the monotonicity of rank.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.GreedyRankBridge {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (toℕ; remQuot; combine)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; length; lookup)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Data.Bool.Base using (if_then_else_)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
import Relation.Binary.PropositionalEquality as ≡
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; module Solve) renaming (dot to dotE)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; rank-identity; rank-cong)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-same-kernel)
open CommutativeRing Field using (_≈_; 0#; 1#)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open import Matrix.Base (CommutativeRing.semiring Field) using (I; _≋_; _·_)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → x ⊗ y ≡ 𝟙
  inv′ {x} nz = inverse x nz

import Arithmetic.TriangularLeftInverse Field inv′ as TLI
open import Arithmetic.RankSeparation Field _≟_ inv′ using (Vec; dot; Sep)
open import Arithmetic.PairwiseFromRank Field _≟_ inv′ using (col)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (rk)
open import Arithmetic.GreedyRank Field _≟_ inv′ using (Ann; Stair; consS; kept; kept-stair; kept-length; kept-ann; ann-kept)

------------------------------------------------------------------------
-- Lists of vectors as matrices

mat : ∀ {d} (xs : List (Vec d)) → Matrix (length xs) d
mat xs = lookup xs

private
  all-lookup : ∀ {d} {φ : Vec d} {xs : List (Vec d)} → Ann φ xs → ∀ k → dot φ (lookup xs k) ≡ 0#
  all-lookup (p ∷ ps) Fin.zero = p
  all-lookup (p ∷ ps) (Fin.suc k) = all-lookup ps k

  lookup-all : ∀ {d} {φ : Vec d} (xs : List (Vec d)) → (∀ k → dot φ (lookup xs k) ≡ 0#) → Ann φ xs
  lookup-all [] f = []
  lookup-all (x ∷ xs) f = f Fin.zero ∷ lookup-all xs (λ k → f (Fin.suc k))

ann⇔kernel : ∀ {d} {φ : Vec d} (xs : List (Vec d)) → Ann φ xs → Kernel (mat xs) φ
ann⇔kernel xs a = all-lookup a

kernel⇒ann : ∀ {d} {φ : Vec d} (xs : List (Vec d)) → Kernel (mat xs) φ → Ann φ xs
kernel⇒ann xs k = lookup-all xs k

------------------------------------------------------------------------
-- A staircase has full rank

private
  sep-at : ∀ {d} {RL : List (Vec d)} → Stair RL → ∀ k →
           Σ (Vec d) λ φ → (∀ l → toℕ k ℕ.< toℕ l → dot φ (lookup RL l) ≡ 0#) × ¬ (dot φ (lookup RL k) ≡ 0#)
  sep-at (consS (φ , kφ , nz) st) Fin.zero = φ , (λ { Fin.zero () ; (Fin.suc l) _ → all-lookup kφ l }) , nz
  sep-at (consS _ st) (Fin.suc k) with sep-at st k
  ... | φ , h , nz = φ , (λ { Fin.zero () ; (Fin.suc l) (s≤s lt) → h l lt }) , nz

  I≡Id : ∀ {n} (i j : Fin n) → I i j ≡ Id n i j
  I≡Id Fin.zero Fin.zero = ≡.refl
  I≡Id Fin.zero (Fin.suc j) = ≡.refl
  I≡Id (Fin.suc i) Fin.zero = ≡.refl
  I≡Id (Fin.suc i) (Fin.suc j) = ≡.trans (I≡Id i j) (≡.sym (does-suc i j))
    where
      does-suc : ∀ {n} (i j : Fin n) → (if does (Fin.suc i ≟ Fin.suc j) then 1# else 0#) ≡ (if does (i ≟ j) then 1# else 0#)
      does-suc i j with i ≟ j
      ... | yes _ = ≡.refl
      ... | no _ = ≡.refl

stair-rank : ∀ {d} {RL : List (Vec d)} → Stair RL → length RL ≤ Solve.rank (mat RL)
stair-rank {d} {RL} st =
  ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (rank-identity n)))
  (ℕP.≤-trans (ℕP.≤-reflexive (rank-cong (λ i j → ≡.trans (≡.sym (I≡Id i j)) (≡.sym (proj₂ (TLI.left-inverse Δ tri) i j)))))
  (ℕP.≤-trans (rank-product L Δ) (Product.rank-productʳ (mat RL) (Φ ᵀ))))
  where
    n = length RL
    Φ : Matrix n d
    Φ k = proj₁ (sep-at st k)
    Δ : Matrix n n
    Δ = mat RL ∙ (Φ ᵀ)
    tri : TLI.Triangular Δ
    tri = record { below = λ {i} {j} lt → proj₁ (proj₂ (sep-at st j)) i lt ; diag = λ i → proj₂ (proj₂ (sep-at st i)) }
    L : Matrix n n
    L = proj₁ (TLI.left-inverse Δ tri)

------------------------------------------------------------------------
-- The flattening

module _ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) where

  -- All columns of T, one per row.
  flat : Matrix (d₃ ℕ.* d₂) d₁
  flat k = col T (proj₁ (remQuot {d₃} d₂ k)) (proj₂ (remQuot {d₃} d₂ k))

  flat-kernel : ∀ {φ} → Kernel flat φ → ∀ l y → dot φ (col T l y) ≡ 0#
  flat-kernel {φ} k l y = ≡.subst (λ p → dot φ (col T (proj₁ p) (proj₂ p)) ≡ 0#) (FinP.remQuot-combine {d₃} {d₂} l y) (k (combine l y))

  kernel-flat : ∀ {φ} → (∀ l y → dot φ (col T l y) ≡ 0#) → Kernel flat φ
  kernel-flat h k = h _ _

  rank-kept : Solve.rank (mat (kept T)) ≡ length (kept T)
  rank-kept = ℕP.≤-antisym (rank≤rows (mat (kept T))) (stair-rank (kept-stair T))

  -- The greedy pivot counts add up to the rank of the flattening.
  rank-flat : Solve.rank flat ≡ Σℕ (rk T)
  rank-flat = ≡.trans (rank-same-kernel flat (mat (kept T)) (λ x k → ann⇔kernel (kept T) (ann-kept T x (flat-kernel k))) (λ x k → kernel-flat (kept-ann T x (kernel⇒ann (kept T) k)))) (≡.trans rank-kept (kept-length T))
