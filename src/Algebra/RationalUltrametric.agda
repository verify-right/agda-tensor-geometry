{-# OPTIONS --safe --without-K #-}
-- Rational merge times: ultrametrics with values in ℚ (≥ 0) give nested partitions.
-- d x x = 0, symmetry, d x z ≤ d x y ⊔ d y z. For t > 0, x ~ₜ y ⇔ d x y < t is an equivalence (`equivalence`),
-- nested in t (`nested`). The ℕ-valued version with the
-- converse from partitions is `Algebra.UltrametricPartition`. "Never merged" (−∞ in the roadmap) is not
-- represented; use a separate top level instead.
module Algebra.RationalUltrametric where

open import Data.Rational.Base using (0ℚ; _<_; _≤_; _⊔_)
open import Data.Rational.Properties using (≤-<-trans; <-≤-trans; ⊔-sel)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Relation.Binary.Structures using (IsEquivalence)

import Algebra.Ultrametric
open module General = Algebra.Ultrametric _≤_ _⊔_ 0ℚ public using (Ultrametric; module Ultrametric; relabel)

module _ {a} {A : Set a} (U : Ultrametric A) where
  open Ultrametric U

  equivalence : ∀ t → 0ℚ < t → IsEquivalence (λ x y → d x y < t)
  equivalence t t>0 = General.balls U record { zero = t>0 ; down = ≤-<-trans ; join = lub< }
    where
    lub< : ∀ {p q} → p < t → q < t → p ⊔ q < t
    lub< {p} {q} h k = [ (λ e → subst (_< t) (sym e) h) , (λ e → subst (_< t) (sym e) k) ]′ (⊔-sel p q)

  nested : ∀ {s t x y} → s ≤ t → d x y < s → d x y < t
  nested s≤t h = <-≤-trans h s≤t
