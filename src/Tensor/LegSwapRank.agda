{-# OPTIONS --safe --without-K #-}
-- The cut rank is unchanged when two adjacent legs on different sides of the cut are exchanged.
--
-- Let s : Swap p fs gs exchange the legs at p and p + 1 (`Tensor.LegSwap`), and let exactly one of the two legs be marked by N.
-- The exchanged mask `swapMask s N` marks the same legs, now at the other positions, so the selected legs keep their order
-- and both sides of the cut have the same shapes, `Sel fs N ≡ Sel gs (swapMask s N)` (`sel-swap`, `unsel-swap`).  The two
-- flattenings differ only by the index map `backIx s` (`merge-swap`), hence
--   `rankCut-swap`  rankCut N T ≡ rankCut (swapMask s N) (swapT s T).
-- Exchanging two legs on the same side permutes rows or columns of the flattening; that case is not needed here, since sorting
-- a mask into a prefix mask exchanges only an unmarked leg with a marked one.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.LegSwapRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor; Index)
open import Tensor.CutRankProduct S using (cat)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; view; view-cat)
open import Tensor.LegSwap S
open import Tensor.LegSwapMask S using (swapMask)
open import Tensor.LegRotationRank isField inverse nontrivial using (rank-flatten-cast; subst-cons)

-- The two exchanged legs lie on different sides of the cut.
Hop : ∀ {p fs gs} → Swap p fs gs → Mask fs → Set
Hop here      (true  , true  , N) = ⊥
Hop here      (true  , false , N) = ⊤
Hop here      (false , true  , N) = ⊤
Hop here      (false , false , N) = ⊥
Hop (there s) (x , N)             = Hop s N

sel-swap : ∀ {p fs gs} (s : Swap p fs gs) (N : Mask fs) → Hop s N → Sel fs N ≡ Sel gs (swapMask s N)
sel-swap here      (true  , false , N) h = refl
sel-swap here      (false , true  , N) h = refl
sel-swap (there s) (true  , N)         h = cong (_ ∷_) (sel-swap s N h)
sel-swap (there s) (false , N)         h = sel-swap s N h

unsel-swap : ∀ {p fs gs} (s : Swap p fs gs) (N : Mask fs) → Hop s N → Unsel fs N ≡ Unsel gs (swapMask s N)
unsel-swap here      (true  , false , N) h = refl
unsel-swap here      (false , true  , N) h = refl
unsel-swap (there s) (true  , N)         h = unsel-swap s N h
unsel-swap (there s) (false , N)         h = cong (_ ∷_) (unsel-swap s N h)

merge-swap : ∀ {p fs gs} (s : Swap p fs gs) (N : Mask fs) (h : Hop s N) (a : Index (Sel fs N)) (b : Index (Unsel fs N)) →
  mergeT N a b ≡ backIx s (mergeT (swapMask s N) (subst Index (sel-swap s N h) a) (subst Index (unsel-swap s N h) b))
merge-swap here      (true  , false , N) h (k , a) (j , b) = refl
merge-swap here      (false , true  , N) h (k , a) (j , b) = refl
merge-swap (there s) (true  , N)         h (i , a) b rewrite subst-cons (sel-swap s N h) i a =
  cong (i ,_) (merge-swap s N h a b)
merge-swap (there s) (false , N)         h a (j , b) rewrite subst-cons (unsel-swap s N h) j b =
  cong (j ,_) (merge-swap s N h a b)

rankCut-swap : ∀ {p fs gs} (s : Swap p fs gs) (N : Mask fs) (h : Hop s N) (T : Tensor fs) →
  rankCut N T ≡ rankCut (swapMask s N) (swapT s T)
rankCut-swap s N h T =
  rank-flatten-cast (sel-swap s N h) (unsel-swap s N h) (view N T) (view (swapMask s N) (swapT s T)) λ a b →
    trans (view-cat N T a b)
    (trans (cong T (merge-swap s N h a b))
           (sym (view-cat (swapMask s N) (swapT s T) _ _)))
