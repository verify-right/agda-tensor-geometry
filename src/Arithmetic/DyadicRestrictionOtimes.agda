{-# OPTIONS --safe --without-K #-}
-- Compatibility of the dyadic comparison ⪯M with the Kronecker product: exact-level lemmas.
--
--     HtRestricts-kron   HtRestricts h S T ⇒ HtRestricts h′ S′ T′ ⇒ HtRestricts (h + h′) (kron z S S′) (kron w T T′)
--
-- The restriction maps of the product are the legwise Kronecker products `product-maps` of the two families; their
-- entries are products of entries (`Ht-*`), so heights add.
module Arithmetic.DyadicRestrictionOtimes where

open import Data.Nat.Base as ℕ using (ℕ) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.RestrictionPower CS using (product-maps; act-product)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (Restricts; restricts)
open import Tensor.Legwise using (Zip; unpair; module Ops)
open import Data.Product.Base using (proj₁; proj₂)
open import Algebra.Bundles using (CommutativeSemiring)
open CommutativeSemiring CS using (*-cong; trans)
open Ops CS using (kron)

private variable
  ds es fs xs ys zs : Shape
  h h′ : ℕ

-- The Kronecker product of two restrictions is a restriction; heights add.
HtRestricts-kron : ∀ {S : Tensor ds} {T : Tensor xs} {S′ : Tensor es} {T′ : Tensor ys}
  (z : Zip _×ₙ_ ds es fs) (w : Zip _×ₙ_ xs ys zs) →
  HtRestricts h S T → HtRestricts h′ S′ T′ → HtRestricts (h +ₙ h′) (kron z S S′) (kron w T T′)
HtRestricts-kron {S = S} {T} {S′} {T′} z w (restricts As e , hA) (restricts Bs e′ , hB) =
  restricts (product-maps z w As Bs) wit , HtMaps-product hA hB
  where
  wit : act (product-maps z w As Bs) (kron z S S′) ≈ᵗ kron w T T′
  wit i = trans (act-product z w As Bs S S′ i) (*-cong (e (proj₁ (unpair w i))) (e′ (proj₂ (unpair w i))))
