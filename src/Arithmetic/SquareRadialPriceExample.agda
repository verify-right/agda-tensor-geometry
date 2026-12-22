{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareRadialPrice` over ℕ with L = 2.
--
-- The star is the restriction of the product of its four wires, entry by entry.
-- The price is `price y T = weight (y 0)`, the weight of the site of the first leg:
-- it satisfies `kept` (restriction preserves the placement) and `merge`
-- (w ≤ w + w).  It is a test of the interface, not a price of the paper.
module Arithmetic.SquareRadialPriceExample where

open import Data.Nat.Base using (ℕ; _+_; _≤_; z≤n)
open import Data.Nat.Properties using (+-*-commutativeSemiring; +-0-commutativeMonoid; ≤-refl; ≤-trans; m≤m+n; +-mono-≤)
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Arithmetic.StarRestriction +-*-commutativeSemiring using (star)
import Arithmetic.SquareStarOrder +-*-commutativeSemiring as Order
open Order using (Site; a; a′; b; b′; O)
open import Arithmetic.SquareProductRestriction +-*-commutativeSemiring using (apply)
import Arithmetic.SquareRadialPrice +-*-commutativeSemiring (λ ()) as Radial
open Radial.At 2 using (product; coordinates; wire₁; wire₂; wire₃; wire₄; module Prices)
open Order.At 2 using (sitesFirst)
open import Arithmetic.SquareRadialStar +-*-commutativeSemiring using (module At)
open At 2 using (legs)

weight : Site → ℕ
weight a  = 1
weight a′ = 2
weight b  = 3
weight b′ = 4
weight O  = 5

price : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → ℕ
price {_ ∷ _} y T = weight (y zero)
price {[]} y T = 0

-- Index (centre, ℓ₁, ℓ₂, ℓ₃, ℓ₄) of the star with ℓ = (1, 0, 1, 0): j encodes (1,0,1,0) in base 2.
j₀ : Fin 16
j₀ = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))

-- Entries of the star and of the product agree; here by computation.
star-entry : star legs (j₀ , suc zero , zero , suc zero , zero , tt) ≡ 0
star-entry = refl

product-entry : product (apply coordinates (j₀ , suc zero , zero , suc zero , zero , tt)) ≡ 0
product-entry = refl

open Prices +-0-commutativeMonoid _≤_ ≤-refl ≤-trans (λ p q → +-mono-≤ p q) price
  (λ _ _ y → ≤-refl) (λ S T is js nzS nzT y → m≤m+n _ _) using (radial-price)

-- The star costs at most the sum of its four wires, here 5 ≤ 5 + (5 + (5 + 5)) at the centre site O.
bound : price sitesFirst (star legs) ≤ (price sitesFirst wire₁ + (price sitesFirst wire₂ + (price sitesFirst wire₃ + price sitesFirst wire₄)))
bound = radial-price zero

value : price sitesFirst (star legs) ≡ 5
value = refl
