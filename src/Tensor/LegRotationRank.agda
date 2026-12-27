{-# OPTIONS --safe --without-K #-}
-- The cut rank is unchanged when the last leg is rotated to the front.
--
-- For S on ds ++ [b], the cut ds | [b] is the prefix mask `pm ds [b]` and the rotated tensor `rotT S` on b ∷ ds has the
-- cut [b] | ds, the mask `headMask ds`.  Row rank equals column rank (`Arithmetic.CroftonRankAdapter.flatten-swap`), so
--   `rankCut-rot`  rankCut (pm ds [b]) S ≡ rankCut (headMask ds) (rotT (snocOf ds b) S).
-- The shapes `Sel (ds ++ [b]) (pm ds [b])` and `ds` agree only propositionally (`sel-pm`); `rank-flatten-cast` transports
-- the flattening along such equalities, and `merge-pm`, `merge-head` identify the merged indices.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.LegRotationRank {q : ℕ}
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
open import Tensor.IndexFin using (enum)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; view; view-cat)
open import Tensor.LegRotation S
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CroftonRankAdapter isField inverse nontrivial using (flatten-swap)

------------------------------------------------------------------------
-- Transport of a flattening along shape equalities

rank-flatten-cast : ∀ {A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) (V : Tensor (A ++ B)) (V′ : Tensor (A′ ++ B′)) →
  (∀ a b → V (cat {A} {B} a b) ≡ V′ (cat {A′} {B′} (subst Index p a) (subst Index q b))) →
  Solve.rank (flatten {A} {B} V) ≡ Solve.rank (flatten {A′} {B′} V′)
rank-flatten-cast {A} {B = B} refl refl V V′ h = rank-cong (λ i j → h (enum A i) (enum B j))

subst-cons : ∀ {d ds ds′} (p : ds ≡ ds′) (i : Fin d) (a : Index ds) →
  subst Index (cong (d ∷_) p) (i , a) ≡ (i , subst Index p a)
subst-cons refl i a = refl

------------------------------------------------------------------------
-- The prefix cut ds | [b]

sel-pm : ∀ ds b → Sel (ds ++ (b ∷ [])) (pm ds (b ∷ [])) ≡ ds
sel-pm []       b = refl
sel-pm (d ∷ ds) b = cong (d ∷_) (sel-pm ds b)

unsel-pm : ∀ ds b → Unsel (ds ++ (b ∷ [])) (pm ds (b ∷ [])) ≡ b ∷ []
unsel-pm []       b = refl
unsel-pm (d ∷ ds) b = unsel-pm ds b

merge-pm : ∀ ds b a c → mergeT (pm ds (b ∷ [])) a c ≡ cat {ds} {b ∷ []} (subst Index (sel-pm ds b) a) (subst Index (unsel-pm ds b) c)
merge-pm []       b a c = refl
merge-pm (d ∷ ds) b (i , a) c =
  trans (cong (i ,_) (merge-pm ds b a c))
        (cong (λ y → cat {d ∷ ds} {b ∷ []} y (subst Index (unsel-pm ds b) c)) (sym (subst-cons (sel-pm ds b) i a)))

rankCut-pm : ∀ ds b (T : Tensor (ds ++ (b ∷ []))) →
  rankCut (pm ds (b ∷ [])) T ≡ Solve.rank (flatten {ds} {b ∷ []} T)
rankCut-pm ds b T = rank-flatten-cast (sel-pm ds b) (unsel-pm ds b) (view (pm ds (b ∷ [])) T) T λ a c →
  trans (view-cat (pm ds (b ∷ [])) T a c) (cong T (merge-pm ds b a c))

------------------------------------------------------------------------
-- The cut [b] | ds of a tensor on b ∷ ds

headMask : ∀ {b} ds → Mask (b ∷ ds)
headMask ds = true , noMask ds

sel-no : ∀ ds → Sel ds (noMask ds) ≡ []
sel-no []       = refl
sel-no (d ∷ ds) = sel-no ds

unsel-no : ∀ ds → Unsel ds (noMask ds) ≡ ds
unsel-no []       = refl
unsel-no (d ∷ ds) = cong (d ∷_) (unsel-no ds)

merge-no : ∀ ds a c → mergeT (noMask ds) a c ≡ subst Index (unsel-no ds) c
merge-no []       a c = refl
merge-no (d ∷ ds) a (j , c) = trans (cong (j ,_) (merge-no ds a c)) (sym (subst-cons (unsel-no ds) j c))

rankCut-head : ∀ {b} ds (T : Tensor (b ∷ ds)) →
  rankCut (headMask {b} ds) T ≡ Solve.rank (flatten {b ∷ []} {ds} T)
rankCut-head {b} ds T = rank-flatten-cast (cong (b ∷_) (sel-no ds)) (unsel-no ds) (view (headMask {b} ds) T) T λ where
  (k , a) c → trans (view-cat (headMask {b} ds) T (k , a) c)
    (cong T (trans (cong (k ,_) (merge-no ds a c))
                   (cong (λ y → cat {b ∷ []} {ds} y (subst Index (unsel-no ds) c)) (sym (subst-cons (sel-no ds) k a)))))

------------------------------------------------------------------------
-- Rotation

snocIx-cat : ∀ ds b (x : Index ds) (k : Fin b) → snocIx (snocOf ds b) x k ≡ cat {ds} {b ∷ []} x (k , tt)
snocIx-cat []       b tt      k = refl
snocIx-cat (d ∷ ds) b (i , x) k = cong (i ,_) (snocIx-cat ds b x k)

rank-rot : ∀ ds b (T : Tensor (ds ++ (b ∷ []))) →
  Solve.rank (flatten {b ∷ []} {ds} (rotT (snocOf ds b) T)) ≡ Solve.rank (flatten {ds} {b ∷ []} T)
rank-rot ds b T = flatten-swap {ds} {b ∷ []} {T} {rotT (snocOf ds b) T} λ a → λ where
  (k , tt) → cong T (snocIx-cat ds b a k)

rankCut-rot : ∀ ds b (T : Tensor (ds ++ (b ∷ []))) →
  rankCut (pm ds (b ∷ [])) T ≡ rankCut (headMask {b} ds) (rotT (snocOf ds b) T)
rankCut-rot ds b T =
  trans (rankCut-pm ds b T) (sym (trans (rankCut-head ds (rotT (snocOf ds b) T)) (rank-rot ds b T)))
