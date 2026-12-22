{-# OPTIONS --safe --without-K #-}
-- Hull invariance for a cut: adding the new seam sites to Z leaves the
-- hull price unchanged, and the same price is carried to the union of
-- the two closed sides.
--
-- Eto, The Integers We Thought We Knew, Theorem A.6(c) ("Cuts") and its
-- proof, Lemma A.8: https://hexagonmath.org/pdf/2612.04265v1#page=45
-- The mask identity Z⁺ ∪ Z⁻ = Z ∪ C is Arithmetic.CutMasks.cut-union;
-- the price identity δ(A ∪ C) ≈ δ A for certified added sites is
-- Arithmetic.PathHull.Geometry.Closure.Exact.hull-invariant. Both are
-- used here, neither is reproved.
--
-- Input: a sign vector ss, a nonempty mask Z, a mask C of added sites,
-- and a `Hull Z` certificate for every site of C. The certificates are
-- arguments: no site of C is searched for and no certificate is built
-- from coordinates. C is a mask of sites of the ambient Fin n; the
-- rational seam point of Arithmetic.CutIntersection is a different
-- representation and is not converted here.
--
-- Output: the two price equalities
--   δ (Z ∪ C)   ≈ δ Z     (`hull-price`)
--   δ (Z⁺ ∪ Z⁻) ≈ δ Z     (`sides-price`)
-- the second obtained from the first by transport along `cut-union`.
--
-- Relation to Arithmetic.CutExcess. Its `cut-hull` consumes the
-- propositional equation δ (Z ∪ C) ≡ δ Z. The equalities above live in
-- the price monoid's equality _≈_, which is not propositional equality
-- in general, and nothing below coerces one into the other. The module
-- `Propositional` takes the reflection _≈_ ⇒ _≡_ as an argument; it
-- holds definitionally when the geometry is instantiated with a monoid
-- whose equality is _≡_ (for example (ℕ, +, 0)).
open import Data.Nat.Base using (ℕ)
module Arithmetic.HullCutPrice {n : ℕ} where

open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.PathHull {n} using (module Geometry)
open import Arithmetic.CutMasks
  using (Sign; closedSide⁺; closedSide⁻; cut-union)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality
  using (_≡_; subst) renaming (sym to ≡-sym)

private
  Mask = Subset n

-- The ambient price geometry of Arithmetic.PathHull, closed under
-- segment insertion (`cancel`) and antisymmetric (`antisym`), so that
-- `hull-invariant` is available.
module Price {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (δ : Mask → Carrier)
  (sub : Prices.Intersecting M _≤_ ref chain mono δ)
  (point : ∀ p → δ ⁅ p ⁆ ≈ ε)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel M _≤_ ref chain mono δ)
  (antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y) where

  open Geometry M _≤_ ref chain mono δ sub point grows public
    using (d; Between; Hull; given; segment)

  private
    module G = Geometry M _≤_ ref chain mono δ sub point grows
    module E = G.Closure.Exact cancel antisym

  -- One cut of a nonempty Z by the signs ss, with the added sites C all
  -- certified to lie in the hull of Z.
  module Cut (ss : Vec Sign n) (Z C : Mask) (ne : Nonempty Z)
    (cert : ∀ {z} → z ∈ C → Hull Z z) where

    -- The two closed sides of Z, each widened by C.
    Z⁺ Z⁻ : Mask
    Z⁺ = closedSide⁺ ss Z C
    Z⁻ = closedSide⁻ ss Z C

    -- Adding the certified sites costs nothing: `hull-invariant`.
    hull-price : δ (Z ∪ C) ≈ δ Z
    hull-price = E.hull-invariant Z C ne cert

    -- The same price for the union of the two closed sides, by transport
    -- along the mask identity Z⁺ ∪ Z⁻ ≡ Z ∪ C.
    sides-price : δ (Z⁺ ∪ Z⁻) ≈ δ Z
    sides-price =
      subst (λ s → δ s ≈ δ Z) (≡-sym (cut-union ss Z C)) hull-price

    -- The hull-invariance premise of Arithmetic.CutExcess.cut-hull, for
    -- a geometry whose monoid equality reflects into _≡_.
    module Propositional (reflect : ∀ {x y} → x ≈ y → x ≡ y) where
      hull-premise : δ (Z ∪ C) ≡ δ Z
      hull-premise = reflect hull-price
