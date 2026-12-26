{-# OPTIONS --safe --without-K #-}
-- Blockwise height-bounded restrictions of direct sums.
--
-- Correspondence with the paper: UNRESOLVED; this is elementary and independent of Definition 5.1.
--
--   HtRestricts-direct   HtRestricts h S S′,  HtRestricts h′ T T′  ⇒  HtRestricts (max h h′) (S ⊕ T) (S′ ⊕ T′)
--
-- The maps are the legwise block-diagonal family `dsumMaps`; its action on a direct sum is `dsum-act`
-- (`Arithmetic.DyadicRestrictionCopies`).  The height is the maximum of the two heights, the sum of the two
-- is not needed.  This is the height-bounded counterpart of `SelRestricts-direct`.
module Arithmetic.DyadicRestrictionDirectHt where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _⊔_) renaming (_+_ to _+ₙ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ)
open import Relation.Binary.PropositionalEquality using (trans; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (HtMaps-mono)
open import Arithmetic.DyadicRestrictionCopies using (dsum-act)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (direct; left; right)

private variable
  ds es fs xs ys zs : Shape

HtRestricts-direct : ∀ {h h′} (z : Zip _+ₙ_ ds es fs) (w : Zip _+ₙ_ xs ys zs)
  {S : Tensor ds} {T : Tensor es} {S′ : Tensor xs} {T′ : Tensor ys} →
  HtRestricts h S S′ → HtRestricts h′ T T′ → HtRestricts (h ⊔ h′) (direct z S T) (direct w S′ T′)
HtRestricts-direct z w {S} {T} {S′} {T′} (restricts As p , hA) (restricts Bs q , hB) =
  restricts (dsumMaps z w As Bs) (λ x → trans (dsum-act z w As Bs S T x)
    (cong₂ ℚ._+_ (act-cong {As = left w} ≋ᵐ-refl p x) (act-cong {As = right w} ≋ᵐ-refl q x)))
  , HtMaps-dsum (HtMaps-mono (NP.m≤m⊔n _ _) hA) (HtMaps-mono (NP.m≤n⊔m _ _) hB)
