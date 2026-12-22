{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareDiagonalPrice` over ℕ at q = 2.
--
-- The price is `price y T = weight (y 0)` with the maximum as price operation.  It
-- satisfies `kept` and the lower merge law (w ⊔ w ≤ w).  It tests the interface and
-- is not a price of the paper.
module Arithmetic.SquareDiagonalPriceExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; _⊔_; _≤_)
open import Data.Nat.Properties using (+-*-commutativeSemiring; ⊔-0-commutativeMonoid; ≤-refl; ≤-trans; ⊔-idem; ≤-reflexive)
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
import Arithmetic.SquareStarOrder +-*-commutativeSemiring as Order
open Order using (Site; a; a′; b; b′; O)
open import Arithmetic.SquarePairedTarget (CommutativeSemiring.semiring +-*-commutativeSemiring) using (U)
import Arithmetic.SquareDiagonalPrice +-*-commutativeSemiring (λ ()) as Diagonal
open Diagonal.At 2 using (product; transport-maps; module Prices)
open Order.At 2 using (sitesLast)
open import Arithmetic.SquareProductRestriction +-*-commutativeSemiring using (apply)

weight : Site → ℕ
weight a  = 1
weight a′ = 2
weight b  = 3
weight b′ = 4
weight O  = 5

price : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → ℕ
price {_ ∷ _} y T = weight (y zero)
price {[]} y T = 0

open Prices ⊔-0-commutativeMonoid _≤_ ≤-trans price
  (λ _ _ y → ≤-refl) (λ S T is js nzS nzT y → ≤-reflexive (⊔-idem _)) 1
  (λ m → ≤-reflexive (sym (⊔-idem 1))) using (pairs-price)

-- At q = 2 the paired target costs at least W = 1 at the placement (a, a′, b, b′, O).
cost : 1 ≤ price sitesLast (U {2})
cost = pairs-price zero

value : price sitesLast (U {2}) ≡ 1
value = refl

-- `U` read through `transport-maps` is the product, at a matched index.
matched : product (zero , zero , zero , zero , zero , tt) ≡ 1
matched = refl

through-transport : U {2} (apply transport-maps (zero , zero , zero , zero , zero , tt)) ≡ 1
through-transport = refl
