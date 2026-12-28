{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad from the price law e{p, q} ≤ 0.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10AllFinal` assumes the comparison e S ≤ e S′ for collinear S, S′ = S ∪ {L, R}. Here it follows from
-- `pair-wire` and `Hy` by `A10AllFinal.flat-cmp-wrap`, so `a10-all⁗` is an instance of `A10AllFinal.a10-all‴`.
open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.A6toA10 using (module Assemble)
import Arithmetic.A10AllFinal
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

module Arithmetic.A10AllFinal2 (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

private
  module RD = OrderedDomain Rad
  module Len = Lengths Rad Rad-embedding
  G = Len.group
  S : List Vec
  S = x ∷ xs

  module A = Assemble Rad Rad-embedding cx cy ρ 0<ρ
  module Ln = Line Rad Rad-embedding cx cy ρ 0<ρ
  module F = Arithmetic.A10AllFinal cx cy ρ 0<ρ x xs inbox RS RB

open F public using (FlatCmpT; PairWireT; Hy‴T; hy‴; flat-cmp-wrap)

-- The fields of `A10AllFinal.Hyps‴`, with `pair-wire` in place of `flat-cmp`.
record Hyps‴ : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice G δL
    Hy : Hy‴T δL listPrice
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    laws1D : Ln.PriceLaws1D P
    pair-wire : PairWireT δL listPrice
    col-off : FlatCmpT δL listPrice → ¬ NonCollinear S → ¬ Ln.OnLine S → A.Col.ColData P S

  with-flat-cmp : F.Hyps‴
  with-flat-cmp = record
    { δL = δL ; listPrice = listPrice ; Hy = Hy ; P = P ; price-eq = price-eq ; laws1D = laws1D
    ; flat-cmp = flat-cmp-wrap δL listPrice Hy pair-wire ; col-off = col-off }

-- Lemma A.10 in Rad: W_S ≤ price S. The type is that of `a10-all‴`; written out here, Agda compares the two
-- copies of W_S and does not finish in three minutes.
a10-all⁗ = λ (H : Hyps‴) → F.a10-all‴ (Hyps‴.with-flat-cmp H)
