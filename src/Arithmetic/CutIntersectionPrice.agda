{-# OPTIONS --safe --without-K #-}
-- The label price of a seam mask whose sites all lie on one segment.
--
-- Eto, The Integers We Thought We Knew, Corollary A.4(c) is the
-- underlying statement; it is formalized as
-- Arithmetic.PathHull.Geometry.Closure.Exact.collinear
-- (https://hexagonmath.org/pdf/2612.04265v1#page=44) and is used here,
-- not reproved.
--
-- Input: a mask K, two of its sites p and q, and a certificate
-- `Between p z q` for every site z of K. `Between p z q` is the reverse
-- triangle bound (d p z ∙ d z q) ≤ d p q of the ambient price geometry.
-- The certificates are arguments: no site of K is searched for and no
-- certificate is derived from coordinates.
--
-- Output: δ K ≈ d p q, the seam label price, and the companion bound
-- d x y ≤ d p q for every pair of sites of K.
--
-- Nothing below discharges Arithmetic.CutExcess. The record
-- `ExcessHypotheses` states exactly what CutExcess.from-widths still
-- needs once the price carrier, its addition and its order are those of
-- this geometry. Collinearity gives the label price only; it does not
-- give the excess inequality.
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutIntersectionPrice {n : ℕ} where

open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.PathHull {n} using (module Geometry)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; Nonempty; _⊆_)
open import Level using (_⊔_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

private
  Site = Fin n
  Mask = Subset n

-- The ambient price geometry of Arithmetic.PathHull, closed under
-- segment insertion (`cancel`) and antisymmetric (`antisym`), so that
-- `collinear` is available.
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
    using (d; Between)

  private
    module G = Geometry M _≤_ ref chain mono δ sub point grows
    module E = G.Closure.Exact cancel antisym

  -- A seam: a mask, two of its sites, and the segment certificates.
  module Seam (K : Mask) (p q : Site) (pk : p ∈ K) (qk : q ∈ K)
    (line : ∀ {z} → z ∈ K → Between p z q) where

    private
      exact : (δ K ≈ d p q) × (∀ {x y} → x ∈ K → y ∈ K → d x y ≤ d p q)
      exact = E.collinear K p q pk qk line

    -- The seam label price: the first component of `collinear`.
    label-price : δ K ≈ d p q
    label-price = proj₁ exact

    -- Every pairwise distance inside the seam is at most the label
    -- price: the second component of `collinear`.
    seam-diameter : ∀ {x y} → x ∈ K → y ∈ K → d x y ≤ d p q
    seam-diameter = proj₂ exact

  ----------------------------------------------------------------------
  -- Scalar compatibility with Arithmetic.CutExcess.
  --
  -- CutExcess is instantiated with G := Carrier, _+_ := _∙_ and
  -- _≤_ := _≤_, the carrier, addition and order of this geometry.
  -- Its remaining parameters are the first six fields below: right
  -- monotonicity, commutativity, associativity and right cancellation
  -- are taken exactly as CutExcess takes them, with commutativity and
  -- associativity propositional.
  --
  -- The last four fields are what CutExcess.from-widths consumes on top
  -- of those laws: width additivity w⁺ + w⁻ ≡ w(Z) + w(K), the three
  -- splittings width = excess + hull, and δ(Z) + w(K) ≤ δ⁺ + δ⁻. The
  -- conclusion (e⁺ + e⁻) ≤ eZ is not derived here.
  record ExcessHypotheses
    (w⁺ w⁻ wZ wK δ⁺ δ⁻ δZ e⁺ e⁻ eZ : Carrier) : Set (c ⊔ o) where
    field
      ≤-refl   : ∀ {x} → x ≤ x
      ≤-trans  : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
      +-monoʳ  : ∀ {x y z} → y ≤ z → (x ∙ y) ≤ (x ∙ z)
      +-comm   : ∀ x y → (x ∙ y) ≡ (y ∙ x)
      +-assoc  : ∀ x y z → ((x ∙ y) ∙ z) ≡ (x ∙ (y ∙ z))
      cancelʳ  : ∀ {x y k} → (x ∙ k) ≤ (y ∙ k) → x ≤ y
      widths   : (w⁺ ∙ w⁻) ≡ (wZ ∙ wK)
      split⁺   : w⁺ ≡ (e⁺ ∙ δ⁺)
      split⁻   : w⁻ ≡ (e⁻ ∙ δ⁻)
      splitZ   : wZ ≡ (eZ ∙ δZ)
      hull-sub : (δZ ∙ wK) ≤ (δ⁺ ∙ δ⁻)
