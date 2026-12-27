{-# OPTIONS --safe --without-K #-}
-- Generalised EPR tensors on a marked set of legs, and the transport of restriction witnesses along deleted legs.
--
-- `EprM P m` has dimension m on the legs marked by the mask P, dimension 1 on the others, and entry 1 when all marked
-- coordinates are equal (as natural numbers) and 0 otherwise.  For two marked legs i, j this is the pair array
-- δ(aᵢ, aⱼ) of `Tensor.EPRPair`; one mask replaces the position arithmetic of `EPRPair`.
--
-- Legs are deleted by `Tensor.LegContraction.contract L φs`, whose restriction witness
-- (`contract-restricts`) targets the tensor `S ∘ dropIx L` on the shape `Collapse fs L` (deleted legs of dimension 1).
--   * `liftMask L P`  the mask on `fs` that marks the same surviving legs as P and none of the deleted ones;
--   * `embed-restricts`  Restricts S (EprM P m) → Restricts (S ∘ dropIx L) (EprM (liftMask L P) m):
--     the new witness uses the old matrix on each surviving leg and the 1 × 1 identity on each deleted leg.
-- Composing with `contract-restricts` by `restricts-trans` transports a witness for a contraction of T to a witness for T.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.EPRMask {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)

Pshape : (fs : Shape) → Mask fs → ℕ → Shape
Pshape []       _        m = []
Pshape (d ∷ fs) (b , P)  m = (if b then m else 1) ∷ Pshape fs P m

-- The coordinates of the marked legs.
marks : ∀ {fs m} (P : Mask fs) → Index (Pshape fs P m) → List ℕ
marks {[]}     _           _        = []
marks {d ∷ fs} (true  , P) (a , x)  = toℕ a ∷ marks P x
marks {d ∷ fs} (false , P) (a , x)  = marks P x

allEq : List ℕ → Bool
allEq []            = true
allEq (x ∷ [])      = true
allEq (x ∷ y ∷ xs)  = (x ≡ᵇ y) ∧ allEq (y ∷ xs)

EprM : ∀ {fs} (P : Mask fs) (m : ℕ) → Tensor (Pshape fs P m)
EprM P m x = if allEq (marks P x) then 1# else 0#

------------------------------------------------------------------------
-- Deleted legs

liftMask : ∀ {fs} (L : Mask fs) → Mask (Unsel fs L) → Mask fs
liftMask {[]}     _           _         = tt
liftMask {d ∷ fs} (true  , L) P         = false , liftMask L P
liftMask {d ∷ fs} (false , L) (b , P)   = b , liftMask L P

dropP : ∀ {fs m} (L : Mask fs) (P : Mask (Unsel fs L)) →
  Index (Pshape fs (liftMask L P) m) → Index (Pshape (Unsel fs L) P m)
dropP {[]}     _           _       _        = tt
dropP {d ∷ fs} (true  , L) P       (_ , x)  = dropP L P x
dropP {d ∷ fs} (false , L) (b , P) (a , x)  = a , dropP L P x

marks-drop : ∀ {fs m} (L : Mask fs) (P : Mask (Unsel fs L)) (x : Index (Pshape fs (liftMask L P) m)) →
  marks P (dropP L P x) ≡ marks (liftMask L P) x
marks-drop {[]}     _           _             _        = ≡.refl
marks-drop {d ∷ fs} (true  , L) P             (_ , x)  = marks-drop L P x
marks-drop {d ∷ fs} (false , L) (true  , P)  (a , x)  = cong (toℕ a ∷_) (marks-drop L P x)
marks-drop {d ∷ fs} (false , L) (false , P)  (a , x)  = marks-drop L P x

liftMaps : ∀ {fs m} (L : Mask fs) (P : Mask (Unsel fs L)) →
  Maps (Pshape (Unsel fs L) P m) (Unsel fs L) → Maps (Pshape fs (liftMask L P) m) (Collapse fs L)
liftMaps {[]}     _           _       []        = []
liftMaps {d ∷ fs} (true  , L) P       As        = I {1} ∷ liftMaps L P As
liftMaps {d ∷ fs} (false , L) (b , P) (A ∷ As)  = A ∷ liftMaps L P As

act-lift : ∀ {fs m} (L : Mask fs) (P : Mask (Unsel fs L)) (As : Maps (Pshape (Unsel fs L) P m) (Unsel fs L))
  (S : Tensor (Unsel fs L)) (x : Index (Pshape fs (liftMask L P) m)) →
  act (liftMaps L P As) (λ y → S (dropIx L y)) x ≈ act As S (dropP L P x)
act-lift {[]}     _           _       []        S tt       = refl
act-lift {d ∷ fs} (true  , L) P       As        S (j , x)  = begin
  sum {1} (λ i → I j i * act (liftMaps L P As) (λ y → S (dropIx L y)) x)
    ≈⟨ sum-cong-≋ {1} (λ i → *-cong (refl {I j i}) (act-lift L P As S x)) ⟩
  sum {1} (λ i → I j i * act As S (dropP L P x))
    ≈⟨ delta-left j (λ _ → act As S (dropP L P x)) ⟩
  act As S (dropP L P x) ∎
act-lift {d ∷ fs} (false , L) (b , P) (A ∷ As)  S (j , x)  =
  sum-cong-≋ (λ i → *-cong refl (act-lift L P As (λ y → S (i , y)) x))

embed-restricts : ∀ {fs m} (L : Mask fs) (P : Mask (Unsel fs L)) {S : Tensor (Unsel fs L)} →
  Restricts S (EprM P m) → Restricts (λ y → S (dropIx L y)) (EprM (liftMask L P) m)
embed-restricts L P {S} (restricts As w) = restricts (liftMaps L P As) λ x →
  trans (act-lift L P As S x)
        (trans (w (dropP L P x))
               (reflexive (cong (λ l → if allEq l then 1# else 0#) (marks-drop L P x))))
