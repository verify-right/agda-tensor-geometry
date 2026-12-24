{-# OPTIONS --safe --without-K #-}
-- Subadditivity of a list price over a cut through a common point.
--
-- Eto, The Integers We Thought We Knew, Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- If Z ⊆ A ∪ B and A, B share a point, then δL Z ≤ δL A + δL B. This is `ListPrice.sub` with
-- I the common members of A and B, monotonicity (`grows`) from Z to A ++ B, and δL I ≥ δL [x] = 0.
-- It supplies `cut-sub` of `A10Collinear⁺.Line⁺.PriceLaws1D⁺` for a price equal to δL; sets A, B
-- without a common point are excluded, which is what makes the law consistent with `pair-wire`.
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Level using () renaming (zero to lzero)
module Arithmetic.ListPriceCutSub (G : OrderedAbelianGroup lzero lzero) where

import Arithmetic.ListPrice as LP
open import Arithmetic.ConvexSplit using (Point)
open import Data.List.Base using (List; _∷_; []; _++_; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-filter⁺; ∈-filter⁻)
import Data.List.Membership.DecPropositional as Dec
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Rational.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool.Base using (Bool; true; false; T)
open import Relation.Nullary.Decidable using (⌊_⌋)

open OrderedAbelianGroup G renaming (Carrier to V)

private
  _∈?_ : (x : Point) (B : List Point) → _
  _∈?_ = Dec._∈?_ (≡-dec _≟_ _≟_)

-- `mono` is the monotonicity of the price on all lists, the empty one included.
cut-sub : ∀ {δL} → LP.ListPrice G δL → (∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → δL Z ≤ δL Z′) →
  ∀ {Z A B x} → (∀ {z} → z ∈ Z → z ∈ A ⊎ z ∈ B) → x ∈ A → x ∈ B → δL Z ≤ (δL A + δL B)
cut-sub {δL} lp mono {Z} {A} {B} {x} cov xA xB =
  ≤-trans (mono (λ {z} m → cover′ (cov m)))
    (≤-trans le0 (sub {A} {B} {I} {x} xI both back))
  where
  open LP.ListPrice lp
  I : List Point
  I = filter (_∈? B) A
  xI : x ∈ I
  xI = ∈-filter⁺ (_∈? B) xA xB
  both : ∀ {y} → y ∈ I → y ∈ A × y ∈ B
  both = ∈-filter⁻ (_∈? B)
  back : ∀ {y} → y ∈ A → y ∈ B → y ∈ I
  back = ∈-filter⁺ (_∈? B)
  cover′ : ∀ {z} → z ∈ A ⊎ z ∈ B → z ∈ (A ++ B)
  cover′ (inj₁ i) = ∈-++⁺ˡ i
  cover′ (inj₂ i) = ∈-++⁺ʳ A i
  le0 : δL (A ++ B) ≤ (δL (A ++ B) + δL I)
  0≤I : 0# ≤ δL I
  0≤I = ≤-trans (≤-reflexive (sym (point x))) (grows (here refl) (λ { (here refl) → xI ; (there ()) }))
  le0 = ≤-trans (≤-reflexive (trans (sym (+-identityˡ _)) (+-comm 0# _)))
    (+-mono-≤ ≤-refl 0≤I)
