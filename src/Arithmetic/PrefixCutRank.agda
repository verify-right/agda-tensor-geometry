{-# OPTIONS --safe --without-K #-}
-- The cut rank of a prefix cut ds | rest equals the rank of the matrix flattening of T.
-- The shapes `Sel (ds ++ rest) (pm ds rest)` and `ds` agree only propositionally (`sel-pm`, `unsel-pm`);
-- `rank-flatten-cast` (Tensor.LegRotationRank) transports the flattening along such equalities, and `merge-pm` identifies the merged indices.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.PrefixCutRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor; Index)
open import Tensor.CutRankProduct S using (cat)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; view; view-cat)
open import Tensor.LegRotationRank isField inverse nontrivial using (rank-flatten-cast; subst-cons)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CroftonRankAdapter isField inverse nontrivial using (flatten-swap)


sel-pm′ : ∀ ds rest → Sel (ds ++ rest) (pm ds rest) ≡ ds
sel-pm′ []       []         = refl
sel-pm′ []       (r ∷ rest) = sel-pm′ [] rest
sel-pm′ (d ∷ ds) rest = cong (d ∷_) (sel-pm′ ds rest)

unsel-pm′ : ∀ ds rest → Unsel (ds ++ rest) (pm ds rest) ≡ rest
unsel-pm′ []       []       = refl
unsel-pm′ []       (r ∷ rest) = cong (r ∷_) (unsel-pm′ [] rest)
unsel-pm′ (d ∷ ds) rest = unsel-pm′ ds rest

merge-pm′ : ∀ ds rest a c → mergeT (pm ds rest) a c ≡ cat {ds} {rest} (subst Index (sel-pm′ ds rest) a) (subst Index (unsel-pm′ ds rest) c)
merge-pm′ []       []         a c = refl
merge-pm′ []       (r ∷ rest) a (j , c) = trans (cong (j ,_) (merge-pm′ [] rest a c)) (sym (subst-cons (unsel-pm′ [] rest) j c))
merge-pm′ (d ∷ ds) rest       (i , a) c =
  trans (cong (i ,_) (merge-pm′ ds rest a c))
        (cong (λ y → cat {d ∷ ds} {rest} y (subst Index (unsel-pm′ ds rest) c)) (sym (subst-cons (sel-pm′ ds rest) i a)))

rankCut-pm′ : ∀ ds rest (T : Tensor (ds ++ rest)) →
  rankCut (pm ds rest) T ≡ Solve.rank (flatten {ds} {rest} T)
rankCut-pm′ ds rest T = rank-flatten-cast (sel-pm′ ds rest) (unsel-pm′ ds rest) (view (pm ds rest) T) T λ a c →
  trans (view-cat (pm ds rest) T a c) (cong T (merge-pm′ ds rest a c))
