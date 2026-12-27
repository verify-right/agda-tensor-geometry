{-# OPTIONS --safe --without-K #-}
-- Slices of a tensor on ds ++ (ls ++ [b]) at an index of the middle legs ls.
-- `lsMask ds ls b` selects the legs ls.  Deleting them leaves the legs ds ++ [b], and the cut ds | ls ++ [b] of T becomes the cut
-- `keptMask N (lsMask ds ls b)`, whose rows are ds and column is b (up to the propositional equalities of shapes, handled
-- by the recursive index maps `selIx`, `rowIx₂`, `colIx₂`).
--   * `block-bridge`   rank (block T l) ≤ rankCut (keptMask N Ls) (slice Ls (selIx l) T)
-- where `block T l` is the ds × b matrix of the slice of T at the ls-index l.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.SliceBridge {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Tensor.Index using (Shape)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import Tensor.CutFlattenProduct isField inverse nontrivial using (reindex-rank)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.CutRankProduct S using (cat)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegSlice S using (slice; slice-entry)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; view; view-cat)
open import Arithmetic.GreedyRankBlocks isField inverse nontrivial using (regroup; block)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)

lsMask : ∀ (ds ls : List ℕ) (b : ℕ) → Mask (ds ++ (ls ++ (b ∷ [])))
lsMask []       []       b = false , tt
lsMask []       (l ∷ ls) b = true , lsMask [] ls b
lsMask (d ∷ ds) ls       b = false , lsMask ds ls b

-- The cut of the slice: ds | b.
Kp : ∀ (ds ls : List ℕ) (b : ℕ) → Mask (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b))
Kp ds ls b = keptMask (pm ds (ls ++ (b ∷ []))) (lsMask ds ls b)

Rows₂ Cols₂ : List ℕ → List ℕ → ℕ → List ℕ
Rows₂ ds ls b = Sel (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b)) (Kp ds ls b)
Cols₂ ds ls b = Unsel (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b)) (Kp ds ls b)

selIx : ∀ (ds ls : List ℕ) (b : ℕ) → Index ls → Index (Sel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b))
selIx []       []       b tt      = tt
selIx []       (d ∷ ls) b (i , l) = i , selIx [] ls b l
selIx (d ∷ ds) ls       b l       = selIx ds ls b l

rowIx₂ : ∀ (ds ls : List ℕ) (b : ℕ) → Index ds → Index (Rows₂ ds ls b)
rowIx₂ []       []       b tt      = tt
rowIx₂ []       (d ∷ ls) b tt      = rowIx₂ [] ls b tt
rowIx₂ (d ∷ ds) ls       b (i , a) = i , rowIx₂ ds ls b a

colIx₂ : ∀ (ds ls : List ℕ) (b : ℕ) → Fin b → Index (Cols₂ ds ls b)
colIx₂ []       []       b y = y , tt
colIx₂ []       (d ∷ ls) b y = colIx₂ [] ls b y
colIx₂ (d ∷ ds) ls       b y = colIx₂ ds ls b y

merge₂ : ∀ (ds ls : List ℕ) (b : ℕ) (a : Index ds) (l : Index ls) (y : Fin b) →
  mergeT (lsMask ds ls b) (selIx ds ls b l) (mergeT (Kp ds ls b) (rowIx₂ ds ls b a) (colIx₂ ds ls b y))
    ≡ cat a (cat l (y , tt))
merge₂ []       []       b tt      tt      y = refl
merge₂ []       (d ∷ ls) b tt      (j , l) y = cong (j ,_) (merge₂ [] ls b tt l y)
merge₂ (d ∷ ds) ls       b (i , a) l       y = cong (i ,_) (merge₂ ds ls b a l y)

block-bridge : ∀ (ds ls : List ℕ) (b : ℕ) (T : Tensor (ds ++ (ls ++ (b ∷ [])))) (l : Index ls) →
  Solve.rank (block {ds} {ls} {b} T (ix ls l))
    ≤ rankCut (Kp ds ls b) (slice (lsMask ds ls b) (selIx ds ls b l) T)
block-bridge ds ls b T l =
  ≤-trans (≤-reflexive (rank-cong {X = block {ds} {ls} {b} T (ix ls l)} {Y = λ x y → flatten {Rows₂ ds ls b} {Cols₂ ds ls b} V (f x) (g y)} eq))
          (reindex-rank f g (flatten {Rows₂ ds ls b} {Cols₂ ds ls b} V))
  where
  S₁ : Tensor (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b))
  S₁ = slice (lsMask ds ls b) (selIx ds ls b l) T
  V : Tensor (Rows₂ ds ls b ++ Cols₂ ds ls b)
  V = view (Kp ds ls b) S₁
  f : Fin (size ds) → Fin (size (Rows₂ ds ls b))
  f x = ix (Rows₂ ds ls b) (rowIx₂ ds ls b (enum ds x))
  g : Fin b → Fin (size (Cols₂ ds ls b))
  g y = ix (Cols₂ ds ls b) (colIx₂ ds ls b y)
  eq : ∀ x y → block {ds} {ls} {b} T (ix ls l) x y ≡ flatten {Rows₂ ds ls b} {Cols₂ ds ls b} V (f x) (g y)
  eq x y = sym (trans (cong₂ (λ r c → V (cat {Rows₂ ds ls b} {Cols₂ ds ls b} r c)) (enum-ix (Rows₂ ds ls b) (rowIx₂ ds ls b (enum ds x))) (enum-ix (Cols₂ ds ls b) (colIx₂ ds ls b y)))
           (trans (view-cat (Kp ds ls b) S₁ (rowIx₂ ds ls b (enum ds x)) (colIx₂ ds ls b y))
           (trans (slice-entry (lsMask ds ls b) (selIx ds ls b l) T (mergeT (Kp ds ls b) (rowIx₂ ds ls b (enum ds x)) (colIx₂ ds ls b y)))
           (trans (cong T (merge₂ ds ls b (enum ds x) l y))
                  (cong (λ l′ → T (cat (enum ds x) (cat l′ (y , tt)))) (sym (enum-ix ls l)))))))

-- Deleting the legs ls leaves the prefix cut ds | [b].
σ-slice : ∀ ds ls b → _≡_ {A = Σ Shape Mask} (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b) , Kp ds ls b) (ds ++ (b ∷ []) , pm ds (b ∷ []))
σ-slice []       []       b = refl
σ-slice []       (l ∷ ls) b = σ-slice [] ls b
σ-slice (d ∷ ds) ls       b = cong (λ (p : Σ Shape Mask) → d ∷ proj₁ p , true , proj₂ p) (σ-slice ds ls b)
