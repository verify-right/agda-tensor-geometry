{-# OPTIONS --safe --without-K #-}
-- The rank price is not a preflat: mean-width law and wire law fail at the square placement.
--
-- Placement y□: a = (1,0), a′ = (−1,0), b = (0,1), b′ = (0,−1), O = (0,0)   (Eto, v1, Example 2.12, Theorem 7.1).
-- A preflat F has (Eto, v1, Definition 3.2, Theorem 3.4)
--   wire law       F(EPR_q ; p, p′) = |p − p′| log q,
--   mean-width law F(⟨q⟩ ; y□) = w(y□) log q,   w(y□) = ½ perimeter = 2√2,
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 .  In the multiplicative scale of `Arithmetic.ProductCarrier`
-- the value of such a law is q^exponent.  The rank price `Arithmetic.RankPrice.price` gives:
--
--   ⟨q⟩ at y□          q⁴  (`Arithmetic.RankPriceDiagonal.price-diag4`)   exponent 4   vs   2√2     (`mean-width-gap`)
--   EPR_q (a, b)       q²  (`price-Eab` for q = 2)                          exponent 2   vs   |a − b| = √2   (`wire-gap`)
--   EPR_q (a, a′)      q²                                                   exponent 2   =    |a − a′| = 2
--   EPR_q (O, v)       q                                                    exponent 1   =    |O − v| = 1   (`Arithmetic.RankPriceWire`)
--
-- Failing interface field: `shared` of `Arithmetic.SquarePlacedValue` (copy charge, an UPPER bound with 4 rank factors,
-- exponent 4 >= 2√2) is satisfied; the preflat mean-width law is the two-sided normalisation F(⟨q⟩; y) = w(y) log q with copy
-- charge w(y), and the exact lower bound exponent 4 vs 2√2 is what fails here.
--
-- The model is the star metric d(O,v) = 1, d(v,v′) = 2, not the Euclidean one.  The interface of
-- `Arithmetic.SquareValuePlaced` only asks for the distances 1 (spokes) and 2 (diagonals) and for the copy charge
-- as an upper bound with exponent 4 ≥ 2√2 (`shared`); the model satisfies all of these and is not a preflat.
-- Exponents are compared in ℚ[√2] (`Arithmetic.RadicalOrder`); the order is decided by `total-NN`.
module Arithmetic.RankPriceMeanWidthGap where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _<_; _≤_; Positive; NonNegative)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.RadicalIndepExample using (sqrt2-irrational)
open import Arithmetic.RadicalLength
open import Arithmetic.RadicalOrder
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.Squarefree using (sf)
open import Arithmetic.ProductCarrier using (_∙_; ι)
open import Arithmetic.RankPricePush using (yv)
open import Arithmetic.RankPrice using (price)
open import Arithmetic.RankPriceDiagonal using (diag4; price-diag4)
open import Arithmetic.RankPriceEPRSites using (Eab; price-Eab)

two : ℚ
two = ℕ→ℚ (sf 2 (λ ()))

0<two : 0ℚ < two
0<two = Q.positive⁻¹ two {{_}}

open Order two 0<two sqrt2-irrational
open Over two 0<two sqrt2-irrational

private
  ge0 : ∀ {p} → .{{_ : NonNegative p}} → 0ℚ ≤ p
  ge0 {p} = Q.nonNegative⁻¹ p

  isLeft : {A B : Set} → A ⊎ B → Set
  isLeft (inj₁ _) = ⊤
  isLeft (inj₂ _) = ⊥

-- Side of the square of sites: |a − b| = |(1,0) − (0,1)| = √2 = (0,1).
side : IsLenR (1ℚ , - 1ℚ) (0ℚ , 1ℚ)
side = mkLen (inj₂ (ge0 , ge0)) refl

-- Mean width of the four sites: half the perimeter 4√2, i.e. 2√2 = √2 + √2.
w□ : R
w□ = (0ℚ , 1ℚ) ⊕ (0ℚ , 1ℚ)

-- The exponent of the rank price on ⟨q⟩ is 4 = 2 + 2, and 4 − 2√2 > 0 (16 > 8).
mean-width-gap : isLeft (total-NN (two + two , - two))
mean-width-gap = tt

mean-width-gap-strict : isLeft (total-NN (- (two + two) , two)) → ⊥
mean-width-gap-strict h = h

-- The price of ⟨2⟩ and ⟨3⟩ at y□ is 2⁴ = 16 and 3⁴ = 81: the exponent does not depend on q.
price-⟨2⟩ : price yv (diag4 2) ≡ ι 16
price-⟨2⟩ = price-diag4 2

price-⟨3⟩ : price yv (diag4 3) ≡ ι 81
price-⟨3⟩ = price-diag4 3

-- Wire law at the adjacent sites a, b: the rank price of EPR₂(a,b) is 2² = 4, exponent 2; |a − b| = √2 < 2.
wire-gap : isLeft (total-NN (two , - 1ℚ))
wire-gap = tt

wire-gap-strict : isLeft (total-NN (- two , 1ℚ)) → ⊥
wire-gap-strict h = h

wire-price : price yv Eab ≡ ι 4
wire-price = price-Eab
