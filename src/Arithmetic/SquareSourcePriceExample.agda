{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareSourcePrice` over ℕ with q = 2, L = 2 and C = [[0, 2], [3, 5]].
--
-- The source entry and the entry of the restricted product agree by computation, at
-- the packed index of `Arithmetic.SquareSourceAliveExample` (value 5).  The price is
-- `price y T = 0`: it satisfies `kept`, `merge` and `adj`, so the example tests the
-- interface only.  It is not a price of the paper.
module Arithmetic.SquareSourcePriceExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n)
open import Data.Nat.Properties using (+-*-commutativeSemiring; +-0-commutativeMonoid; ≤-refl; ≤-trans; +-mono-≤)
open import Data.List.Base using (length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
import Arithmetic.SquareStarOrder +-*-commutativeSemiring as Order
open import Arithmetic.SquareProductRestriction +-*-commutativeSemiring using (apply)
open import Arithmetic.SquarePriceTransport +-*-commutativeSemiring using (module Placed)
import Arithmetic.SquareSourceAlive +-*-commutativeSemiring as Alive
import Arithmetic.SquareSourcePrice +-*-commutativeSemiring (λ ()) as SourcePrice
open import Arithmetic.SquareSupplyRestriction +-*-commutativeSemiring as Restriction
open SourcePrice.At 2 2 using (product; coordinates; module Prices; wire₁; wire₂; wire₃; wire₄)
open Restriction.At 2 2 using (source)
open Order.At 2 using (sitesLast)

C : Fin 2 → Fin 2 → ℕ
C zero zero = 0
C zero (suc _) = 2
C (suc _) zero = 3
C (suc _) (suc _) = 5

-- Source index with primary labels (1, 1, 1, 1), node labels (0, 1, 0, 1), centre packing them.
idx = Alive.At.index 2 2 1′ 1′ zero (suc zero) zero (suc zero)
  where 1′ = suc zero

entry-source : source C idx ≡ 5
entry-source = refl

-- The restricted product has the same entry.
entry-product : product C (apply coordinates idx) ≡ 5
entry-product = refl

price : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → ℕ
price y T = 0

adj : Placed.Adjoin _≤_ ≤-refl ≤-trans price
adj = record { splice-price = λ ds es T i nz y → z≤n }

open Prices +-0-commutativeMonoid _≤_ ≤-refl ≤-trans (λ p q → +-mono-≤ p q) price
  (λ _ _ y → z≤n) (λ S T is js nzS nzT y → z≤n) (Placed.Adjoin.end4 adj) using (source-price)

-- price (source C) ≤ price (square C) + 0, with C 1 1 = 5 apart from zero and label m = 0.
bound : price sitesLast (source C) ≤ 0
bound = source-price C (suc zero) (suc zero) (λ ()) zero z≤n
