{-# OPTIONS --safe --without-K #-}
-- A three-site universe cut into two closed sides, with one added site.
--
-- Z = {a, b}, C = {z}, and z is certified to lie on the segment ab by a
-- supplied `Between a z b`. The signs put a strictly on the nonnegative
-- side, b strictly on the nonpositive side and z on the cutting line.
--
-- The geometry is instantiated with the commutative monoid (ℕ, +, 0) and
-- the order _≤_ on ℕ. Its monoid equality is propositional equality, so
-- there the price equality _≈_ and _≡_ agree and the reflection taken by
-- `Price.Cut.Propositional` is the identity. No numeric value of δ is
-- assumed: δ, submodularity, the point law and monotonicity are all
-- arguments.
module Arithmetic.HullCutPriceExample where

open import Arithmetic.HullCutPrice {3} using (module Price)
open import Arithmetic.Intersecting {3} using (module Prices)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖; closedSide⁺; closedSide⁻)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∪_; _⊆_; Nonempty; inside; outside)
open import Data.Fin.Subset.Properties using (x∈⁅y⁆⇒x≡y)
open import Data.Vec.Base using (Vec; []; _∷_; here; there)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

private
  a b z : Fin 3
  a = zero
  b = suc zero
  z = suc (suc zero)

  -- The original sites and the added one.
  Z C : Subset 3
  Z = inside ∷ inside ∷ outside ∷ []
  C = ⁅ z ⁆

  -- a is strictly positive, b strictly negative, z on the line.
  signs : Vec Sign 3
  signs = ⊕ ∷ ⊖ ∷ 0s ∷ []

-- The two closed sides, each widened by C, computed from the signs.
side⁺-value : closedSide⁺ signs Z C ≡ inside ∷ outside ∷ inside ∷ []
side⁺-value = refl

side⁻-value : closedSide⁻ signs Z C ≡ outside ∷ inside ∷ inside ∷ []
side⁻-value = refl

-- Their union is Z ∪ C, as `cut-union` states in general.
sides-cover : closedSide⁺ signs Z C ∪ closedSide⁻ signs Z C ≡ Z ∪ C
sides-cover = refl

private
  module P = Prices N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans N.+-mono-≤

module Segment (δ : Subset 3 → ℕ) (sub : P.Intersecting δ)
  (point : ∀ i → δ ⁅ i ⁆ ≡ 0)
  (grows : ∀ {I J} → Nonempty I → I ⊆ J → δ I ≤ δ J) where

  private
    module Q = Price N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans
      N.+-mono-≤ δ sub point grows (λ B _ → N.+-cancelʳ-≤ (δ B)) N.≤-antisym

  -- z lies on the segment ab: the reverse triangle bound is supplied.
  module _ (azb : Q.Between a z b) where

    private
      tree : Q.Hull Z z
      tree = Q.segment {Z} {a} {z} {b} (Q.given here) (Q.given (there here)) azb

      module Added = Q.Cut signs Z C (a , here)
        (λ h → subst (Q.Hull Z) (sym (x∈⁅y⁆⇒x≡y z h)) tree)

    -- Adding the certified site leaves the price unchanged.
    added-price : δ (Z ∪ C) ≡ δ Z
    added-price = Added.hull-price

    -- The union of the two closed sides has the original price.
    union-price : δ (closedSide⁺ signs Z C ∪ closedSide⁻ signs Z C) ≡ δ Z
    union-price = Added.sides-price

    -- Over (ℕ, +, 0) the monoid equality is _≡_, so the reflection taken
    -- by `Propositional` is the identity.
    private
      module Premise = Added.Propositional (λ p → p)

    cut-excess-premise : δ (Z ∪ C) ≡ δ Z
    cut-excess-premise = Premise.hull-premise
