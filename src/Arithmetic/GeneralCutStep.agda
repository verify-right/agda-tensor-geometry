{-# OPTIONS --safe --without-K #-}
-- The contraction step of the cut extraction, between the mask view and the regrouped view.
--
-- Setting. T has legs ds ++ (ls ++ [b]).  The cut N = `Nk` is the legs of ds (cut I); the contracted leg k₀ is the
-- last one.  Contracting k₀ with u (`Tensor.LegSlice.contract1`) leaves a tensor S₂ on ds ++ ls with the cut N′
-- (`Tensor.MaskShape.keptMask`).  The three-leg view `Arithmetic.GreedyRankBlocks.regroup T` has the matrix
-- `contract₂ (regroup T) u` = [M₀u … Mₙ₋₁u] (`Arithmetic.PairwiseWitness`).
--   * `rank-bridge`  rank (contract₂ (regroup T) u) ≤ rankCut N′ S₂.
-- The row and column shapes `Sel`/`Unsel` of N′ equal `ds` and `ls` only propositionally; the maps `rowIx`, `colIx`
-- and `lastIx` are defined by recursion on ds and ls, so no transport is used.  `lastIx` converts u from the
-- dimension `lookup … k₀`, which is b only propositionally.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.GeneralCutStep {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Bool.Base using (true)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (false)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz

  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankReindex isField inverse nontrivial using (rank-reindex-≤)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.CutRankProduct S using (cat)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegSlice S using (contract1)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; view; view-cat)
open import Arithmetic.GreedyRankBlocks isField inverse nontrivial using (regroup)
open import Arithmetic.PairwiseWitness S using (contract₂)
open import Matrix.Base (CommutativeRing.semiring Field) using (sum; sum-cong-≋)
open CommutativeRing Field using (Carrier; _*_)
open import Tensor.Restriction S using (Restricts)
open import Tensor.LegSlice S using (contract1-restricts)
open import Tensor.LegSliceRank isField inverse nontrivial using (rank-contract1)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (rk; Scalars)
open import Arithmetic.PairwiseCount using (supp)
open import Arithmetic.BlockContractionVector isField inverse nontrivial using (contract-vector)


------------------------------------------------------------------------
-- The cut and the contracted leg

-- The last leg of ds ++ (ls ++ [b]).
K : ∀ (ds ls : List ℕ) (b : ℕ) → Fin (length (ds ++ (ls ++ (b ∷ []))))
K []       []       b = zero
K []       (d ∷ ls) b = suc (K [] ls b)
K (d ∷ ds) ls       b = suc (K ds ls b)

-- The cut N = the legs of ds.
pm : ∀ (ds rest : List ℕ) → Mask (ds ++ rest)
pm []       rest = noMask rest
pm (d ∷ ds) rest = true , pm ds rest

Uk : ∀ (ds ls : List ℕ) (b : ℕ) → Mask (ds ++ (ls ++ (b ∷ [])))
Uk ds ls b = unitMask (ds ++ (ls ++ (b ∷ []))) (K ds ls b)

-- The cut N′ of S₂ = contract1 (K ds ls b) u T, and its row and column shapes.
Nk : ∀ (ds ls : List ℕ) (b : ℕ) → Mask (Unsel (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b))
Nk ds ls b = keptMask (pm ds (ls ++ (b ∷ []))) (Uk ds ls b)

Rows Cols : List ℕ → List ℕ → ℕ → List ℕ
Rows ds ls b = Sel (Unsel (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b)) (Nk ds ls b)
Cols ds ls b = Unsel (Unsel (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b)) (Nk ds ls b)

-- The dimension of the contracted leg, and the identification with b.
Dim : List ℕ → List ℕ → ℕ → ℕ
Dim ds ls b = lookup (ds ++ (ls ++ (b ∷ []))) (K ds ls b)

lastIx : ∀ (ds ls : List ℕ) (b : ℕ) → Fin (Dim ds ls b) → Fin b
lastIx []       []       b y = y
lastIx []       (d ∷ ls) b y = lastIx [] ls b y
lastIx (d ∷ ds) ls       b y = lastIx ds ls b y

rowIx : ∀ (ds ls : List ℕ) (b : ℕ) → Index ds → Index (Rows ds ls b)
rowIx []       []       b tt      = tt
rowIx []       (d ∷ ls) b tt      = rowIx [] ls b tt
rowIx (d ∷ ds) ls       b (i , a) = i , rowIx ds ls b a

colIx : ∀ (ds ls : List ℕ) (b : ℕ) → Index ls → Index (Cols ds ls b)
colIx []       []       b tt       = tt
colIx []       (d ∷ ls) b (j , l)  = j , colIx [] ls b l
colIx (d ∷ ds) ls       b l        = colIx ds ls b l

-- sum over the identified dimension
sum-last : ∀ (ds ls : List ℕ) (b : ℕ) (f : Fin b → Carrier) → sum {Dim ds ls b} (f ∘ lastIx ds ls b) ≡ sum {b} f
sum-last []       []       b f = refl
sum-last []       (d ∷ ls) b f = sum-last [] ls b f
sum-last (d ∷ ds) ls       b f = sum-last ds ls b f

-- The entry of S₂ at the cut indices of (a , l) is the contraction of the column of T.
entry : ∀ (ds ls : List ℕ) (b : ℕ) (T : Tensor (ds ++ (ls ++ (b ∷ [])))) (u : Fin (Dim ds ls b) → Carrier) (a : Index ds) (l : Index ls) →
  contract1 (ds ++ (ls ++ (b ∷ []))) (K ds ls b) u T (mergeT (Nk ds ls b) (rowIx ds ls b a) (colIx ds ls b l))
    ≡ sum {Dim ds ls b} (λ y → u y * T (cat a (cat l (lastIx ds ls b y , tt))))
entry []       []       b T u tt      tt      = refl
entry []       (d ∷ ls) b T u tt      (j , l) = entry [] ls b (λ r → T (j , r)) u tt l
entry (d ∷ ds) ls       b T u (i , a) l       = entry ds ls b (λ r → T (i , r)) u a l

------------------------------------------------------------------------
-- The bridge

rank-bridge : ∀ (ds ls : List ℕ) (b : ℕ) (T : Tensor (ds ++ (ls ++ (b ∷ [])))) (u : Fin b → Carrier) →
  Solve.rank (contract₂ (regroup {ds} {ls} {b} T) u)
    ℕ.≤ rankCut (Nk ds ls b) (contract1 (ds ++ (ls ++ (b ∷ []))) (K ds ls b) (u ∘ lastIx ds ls b) T)
rank-bridge ds ls b T u =
  ≤-trans (≤-reflexive (rank-cong {X = contract₂ (regroup {ds} {ls} {b} T) u} {Y = λ x l → flatten {Rows ds ls b} {Cols ds ls b} V (f x) (g l)} eq))
          (rank-reindex-≤ f g (flatten {Rows ds ls b} {Cols ds ls b} V))
  where
  S₂ : Tensor (Unsel (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b))
  S₂ = contract1 (ds ++ (ls ++ (b ∷ []))) (K ds ls b) (u ∘ lastIx ds ls b) T
  V : Tensor (Rows ds ls b ++ Cols ds ls b)
  V = view (Nk ds ls b) S₂
  f : Fin (size ds) → Fin (size (Rows ds ls b))
  f x = ix (Rows ds ls b) (rowIx ds ls b (enum ds x))
  g : Fin (size ls) → Fin (size (Cols ds ls b))
  g l = ix (Cols ds ls b) (colIx ds ls b (enum ls l))
  eq : ∀ x l → contract₂ (regroup {ds} {ls} {b} T) u x l ≡ flatten {Rows ds ls b} {Cols ds ls b} V (f x) (g l)
  eq x l = sym (trans (cong₂ (λ r c → V (cat {Rows ds ls b} {Cols ds ls b} r c)) (enum-ix (Rows ds ls b) (rowIx ds ls b (enum ds x))) (enum-ix (Cols ds ls b) (colIx ds ls b (enum ls l))))
           (trans (view-cat (Nk ds ls b) S₂ (rowIx ds ls b (enum ds x)) (colIx ds ls b (enum ls l)))
           (trans (entry ds ls b T (u ∘ lastIx ds ls b) (enum ds x) (enum ls l))
                  (sum-last ds ls b (λ y → u y * T (cat (enum ds x) (cat (enum ls l) (y , tt))))))))

------------------------------------------------------------------------
-- The contraction step

maskAt-pm : ∀ (ds ls : List ℕ) (b : ℕ) → maskAt (ds ++ (ls ++ (b ∷ []))) (pm ds (ls ++ (b ∷ []))) (K ds ls b) ≡ false
maskAt-pm []       []       b = refl
maskAt-pm []       (d ∷ ls) b = maskAt-pm [] ls b
maskAt-pm (d ∷ ds) ls       b = maskAt-pm ds ls b

-- The contracted tensor S₂.
S₂ : ∀ (ds ls : List ℕ) (b : ℕ) → (Fin b → Carrier) → Tensor (ds ++ (ls ++ (b ∷ []))) → Tensor (Unsel (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b))
S₂ ds ls b u T = contract1 (ds ++ (ls ++ (b ∷ []))) (K ds ls b) (u ∘ lastIx ds ls b) T

-- Given u with c₊ ≤ rank [Mᵢu]: the restriction, the lower bound and the upper bound for the cut rank.
step : ∀ (ds ls : List ℕ) (b c : ℕ) (T : Tensor (ds ++ (ls ++ (b ∷ [])))) (u : Fin b → Carrier) →
  c ℕ.≤ Solve.rank (contract₂ (regroup {ds} {ls} {b} T) u) →
  Restricts T (λ x → S₂ ds ls b u T (dropIx (Uk ds ls b) x))
  × (c ℕ.≤ rankCut (Nk ds ls b) (S₂ ds ls b u T))
  × (rankCut (Nk ds ls b) (S₂ ds ls b u T) ℕ.≤ rankCut (pm ds (ls ++ (b ∷ []))) T)
step ds ls b c T u c≤ =
  contract1-restricts (ds ++ (ls ++ (b ∷ []))) (K ds ls b) (u ∘ lastIx ds ls b) T
    , ≤-trans c≤ (rank-bridge ds ls b T u)
    , rank-contract1 (ds ++ (ls ++ (b ∷ []))) (pm ds (ls ++ (b ∷ []))) (K ds ls b) (maskAt-pm ds ls b) (u ∘ lastIx ds ls b) T

-- With R + 1 distinct scalars and c₊ ≤ R there is u such that contracting the last leg with it
-- is a restriction of T, keeps c₊ ≤ R_{N′}(S₂), and does not raise the cut rank of T.
contract-step : ∀ (ds ls : List ℕ) (b R : ℕ) (T : Tensor (ds ++ (ls ++ (b ∷ [])))) →
  Scalars b R → Σℕ (supp (rk (regroup {ds} {ls} {b} T))) ℕ.≤ R →
  Σ (Fin b → Carrier) λ u →
    Restricts T (λ x → S₂ ds ls b u T (dropIx (Uk ds ls b) x))
    × (Σℕ (supp (rk (regroup {ds} {ls} {b} T))) ℕ.≤ rankCut (Nk ds ls b) (S₂ ds ls b u T))
    × (rankCut (Nk ds ls b) (S₂ ds ls b u T) ℕ.≤ rankCut (pm ds (ls ++ (b ∷ []))) T)
contract-step ds ls b R T sc c≤R = go (contract-vector (regroup {ds} {ls} {b} T) sc c≤R)
  where
  go : (Σ (Fin b → Carrier) λ u → Σℕ (supp (rk (regroup {ds} {ls} {b} T))) ℕ.≤ Solve.rank (contract₂ (regroup {ds} {ls} {b} T) u)) →
    Σ (Fin b → Carrier) λ u →
      Restricts T (λ x → S₂ ds ls b u T (dropIx (Uk ds ls b) x))
      × (Σℕ (supp (rk (regroup {ds} {ls} {b} T))) ℕ.≤ rankCut (Nk ds ls b) (S₂ ds ls b u T))
      × (rankCut (Nk ds ls b) (S₂ ds ls b u T) ℕ.≤ rankCut (pm ds (ls ++ (b ∷ []))) T)
  go (u , c≤) = u , step ds ls b _ T u c≤
