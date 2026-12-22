{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquarePowerPrice` over ℕ with the maximum as price operation.
--
-- The price is `price y T = weight (y 0)`, which is 1 at the placement (a, a′, b, b′, O),
-- and W q = 1 for all q.  These satisfy the hypotheses (1 ⊔ 1 ≤ 1); they test the
-- interface and are not the prices of the paper.
module Arithmetic.SquarePowerPriceExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; _⊔_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-*-commutativeSemiring; ⊔-0-commutativeMonoid; ≤-refl; ≤-trans; ⊔-idem; ≤-reflexive)
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
import Arithmetic.SquareStarOrder +-*-commutativeSemiring as Order
open Order using (Site; a; a′; b; b′; O)
open import Arithmetic.SquarePairedTarget (CommutativeSemiring.semiring +-*-commutativeSemiring) using (U)
import Arithmetic.SquarePowerPrice +-*-commutativeSemiring (λ ()) ⊔-0-commutativeMonoid _≤_ ≤-trans as Power

weight : Site → ℕ
weight a  = 1
weight a′ = 2
weight b  = 3
weight b′ = 4
weight O  = 5

price : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → ℕ
price {_ ∷ _} y T = weight (y zero)
price {[]} y T = 0

open Power.Prices price (λ _ _ y → ≤-refl) (λ S T is js nzS nzT y → ≤-reflexive (⊔-idem _))
  (λ _ → 1) (λ m n pm pn → ≤-reflexive (⊔-idem 1)) (λ q m → ≤-reflexive (sym (⊔-idem 1)))
  using (power-price)

-- At q = 3: W 3 ⊔ W 3 ≤ price U.
cost : (1 ⊔ 1) ≤ price (Order.At.sitesLast 3) (U {3})
cost = power-price {3} (s≤s z≤n)
