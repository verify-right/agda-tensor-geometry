{-# OPTIONS --safe --without-K #-}
-- Base case k = 2 of the cut extraction: a two-leg tensor restricts to the EPR pair of size equal to its rank.
--
-- Setting. K is a commutative ring with decidable equality and inverses of nonzero elements (no field-size hypothesis),
-- T : d₁ · d₂ a matrix N(x,y) = T(x,y).  The greedy pivots of its columns (`Arithmetic.PairwiseFill.greedy`, on T
-- viewed as a three-leg tensor with a single slice) are columns y₀,…,y_{q−1}, each outside the span of the earlier ones.
-- Results.
--   * `base2`: Restricts T (EPRPair 2 0 1 (pivotCount T)), by leg maps (A, Sel ys) with A·N·Selᵀ = I
--     (Arithmetic.PairwiseFromRank.staircase).
--   * `pivotCount T` is the number of greedy pivots, the dimension of the column space; `Arithmetic.GreedyRank.kept-ann`
--     says the kept columns have the same vanishing functionals as all columns.  Over a finite field it equals the rank
--     of the flattening (`Arithmetic.PairwiseBaseRank.pivotCount-rank`).
-- For a general K the rank of a matrix is not defined without this greedy count; any statement "q ≥ rank" over K means
-- q ≥ `pivotCount T`.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.PairwiseBase {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.List.Base using (List; []; _∷_; length; lookup; allFin)
open import Data.Unit.Base using (tt)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _ᵀ; I; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
open import Tensor.Finite commutativeSemiring using (Tensor; _∷_; []; act)
open import Tensor.Restriction commutativeSemiring using (Restricts; restricts)
open import Tensor.EPRPair commutativeSemiring using (EPRPair; I-≡ᵇ)
open import Arithmetic.RankSeparation R _≟_ inv using (Vec; Sep)
open import Arithmetic.PairwiseFromRank R _≟_ inv using (staircase; Sel; Earlier; col)
open import Arithmetic.PairwiseFill R _≟_ inv using (Piv; greedy; CtxAt; sep-at; cover; pivots; rk)

-- The two-leg tensor as a three-leg tensor with one slice.
lift3 : ∀ {d₁ d₂} → Tensor (d₁ ∷ d₂ ∷ []) → Tensor (d₁ ∷ d₂ ∷ 1 ∷ [])
lift3 T (x , y , _ , tt) = T (x , y , tt)

-- The greedy pivot columns of T, and their number.
pivotCols : ∀ {d₁ d₂} → Tensor (d₁ ∷ d₂ ∷ []) → List (Fin d₂)
pivotCols T = proj₁ (pivots (lift3 T) zero)

pivotCount : ∀ {d₁ d₂} → Tensor (d₁ ∷ d₂ ∷ []) → ℕ
pivotCount T = length (pivotCols T)

private
  two-leg : ∀ {r d₁ d₂} (A : Matrix r d₁) (B : Matrix r d₂) (N : Matrix d₁ d₂) a b →
            sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * N x y)) ≈ ((A · N) · B ᵀ) a b
  two-leg {d₁ = d₁} {d₂} A B N a b = begin
    sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * N x y))
      ≈⟨ sum-cong-≋ {d₁} (λ x → *-distribˡ-sum {d₂} (A a x) (λ y → B b y * N x y)) ⟩
    sum {d₁} (λ x → sum {d₂} (λ y → A a x * (B b y * N x y)))
      ≈⟨ ∑-comm {d₁} {d₂} (λ x y → A a x * (B b y * N x y)) ⟩
    sum {d₂} (λ y → sum {d₁} (λ x → A a x * (B b y * N x y)))
      ≈⟨ sum-cong-≋ {d₂} (λ y → sum-cong-≋ {d₁} (λ x → swap3 (A a x) (B b y) (N x y))) ⟩
    sum {d₂} (λ y → sum {d₁} (λ x → (A a x * N x y) * B b y))
      ≈⟨ sum-cong-≋ {d₂} (λ y → sym (*-distribʳ-sum {d₁} (B b y) (λ x → A a x * N x y))) ⟩
    ((A · N) · B ᵀ) a b ∎
    where
    swap3 : ∀ a b n → a * (b * n) ≈ (a * n) * b
    swap3 a b n = trans (*-cong refl (*-comm b n)) (sym (*-assoc a n b))

-- Leg maps (A, B) with A·N·Bᵀ = I restrict a matrix to the EPR pair of size r.
two-wide : ∀ {r d₁ d₂} (T : Tensor (d₁ ∷ d₂ ∷ [])) (A : Matrix r d₁) (B : Matrix r d₂) →
           (∀ a b → ((A · (λ x y → T (x , y , tt))) · B ᵀ) a b ≈ I a b) →
           Restricts T (EPRPair 2 0 1 r)
two-wide {r} T A B h = restricts (A ∷ B ∷ []) w
  where
  w : ∀ ix → act (A ∷ B ∷ []) T ix ≈ EPRPair 2 0 1 r ix
  w (a , b , tt) = trans (two-leg A B (λ x y → T (x , y , tt)) a b) (trans (h a b) (reflexive (I-≡ᵇ a b)))

-- Pivots of the columns of T, each separated from the earlier pivots, give leg maps with A·N·Selᵀ = I.
base2-piv : ∀ {d₁ d₂} (T : Tensor (d₁ ∷ d₂ ∷ [])) {W ks} → Piv (lift3 T) zero W ks →
            Restricts T (EPRPair 2 0 1 (length ks))
base2-piv {d₁} {d₂} T {W} {ks} p = two-wide T (proj₁ st) (Sel ys) (proj₂ st)
  where
  ys = lookup ks
  N : Matrix d₁ d₂
  N x y = T (x , y , tt)
  sep = sep-at (lift3 T) zero p
  Φ : Matrix (length ks) d₁
  Φ k = proj₁ (sep k)
  tri : ∀ {k l} → l < k → (Φ · N) k (ys l) ≈ 0#
  tri {k} {l} lk = trans (sum-cong-≋ {d₁} (λ x → *-comm _ _)) (All.lookup (proj₁ (proj₂ (sep k))) (cover (lift3 T) zero ks lk))
  nz : ∀ k → ¬ ((Φ · N) k (ys k) ≈ 0#)
  nz k e = proj₂ (proj₂ (sep k)) (trans (sym (sum-cong-≋ {d₁} (λ x → *-comm _ _))) e)
  st = staircase N Φ ys tri nz

-- Base case k = 2.
base2 : ∀ {d₁ d₂} (T : Tensor (d₁ ∷ d₂ ∷ [])) → Restricts T (EPRPair 2 0 1 (pivotCount T))
base2 T = base2-piv T (proj₂ (pivots (lift3 T) zero))
