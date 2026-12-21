{-# OPTIONS --safe --without-K #-}
-- The filtered centre sum, with the node sums moved outside.
--
-- SquareLeadingTerm.coefficient sums over centre labels g, g′ ≤ n. The summand
-- tests the ε-degree square-exponent and, on a hit, multiplies the two diagonal
-- filters by the centre weight. That degree takes the output labels and the
-- centre labels. It takes no node index. Each filter is itself a sum over the
-- node list, and SquareFilterSum identifies the product of those sums with
-- SquareFilterPair.paired.
--
-- Because the degree test ignores the node index, it passes through both node
-- sums. Finite-sum interchange then moves the two node sums past the two centre
-- sums. The resulting expression is SquareLeadingTerm.coefficient. The value of
-- the leading coefficient is not recomputed.
--
-- The four-sum exchange is semiring distributivity. The diagonal filters are
-- stated for a commutative ring.
-- Eto, Theorem 7.8, the filtered centre sum.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareFilterInterchange where

module Interchange {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R renaming (_*_ to _·_)
  open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid
    using (∑-distrib-+)
  open import Data.Fin.Base using (Fin; toℕ)
  open import Data.List.Base using (List; length)
  open import Data.Nat.Base using (ℕ; zero; suc; _*_; _<_; _≤_)
  open import Data.Nat.Properties using (_≟_)
  open import Data.Product.Base using (_×_; _,_)
  open import Relation.Binary.PropositionalEquality using (_≡_)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
  open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero; *-distribʳ-sum)
  open import Polynomial.UnitNodeVanishing R using (Sep)
  open import Arithmetic.SquareFilterExponent using (square-exponent)
  open import Arithmetic.SquareFilterPair using (module Pair)
  open import Arithmetic.SquareFilterSum using (module Diagonals)
  open import Arithmetic.SquareLeadingTerm using (module Leading)
  open import Arithmetic.SquareWeights R using (Weight; entry; inverse)
  open Leading R using (sum<; pick)

  sum<-cong : ∀ {m} {f g : ℕ → Carrier} → (∀ t → f t ≈ g t) → sum< m f ≈ sum< m g
  sum<-cong {m = zero} eq = refl
  sum<-cong {m = suc m} eq = +-cong (sum<-cong {m = m} eq) (eq m)

  -- A node sum passes a centre sum. The summand may still mention both indices.
  swap : ∀ {m p} (f : Fin p → ℕ → Carrier) →
    sum {p} (λ i → sum< m (f i)) ≈ sum< m (λ t → sum {p} (λ i → f i t))
  swap {m = zero} {p = p} f = sum-zero p
  swap {m = suc m} {p = p} f = begin
    sum (λ i → sum< (suc m) (f i))
      ≈⟨ ∑-distrib-+ (λ i → sum< m (f i)) (λ i → f i m) ⟩
    sum (λ i → sum< m (f i)) + sum (λ i → f i m)
      ≈⟨ +-cong (swap {m = m} {p = p} f) refl ⟩
    sum< m (λ t → sum (λ i → f i t)) + sum (λ i → f i m) ∎

  -- The decision is fixed before either node index is summed.
  nodes-out : ∀ {p q x y} (d : Dec (x ≡ y)) (f : Fin p → Fin q → Carrier) →
    sum {p} (λ i → sum {q} (λ j → pick d (f i j)))
      ≈ pick d (sum {p} (λ i → sum {q} (λ j → f i j)))
  nodes-out d f = begin
    sum (λ i → sum (λ j → pick d (f i j)))
      ≈⟨ sum-cong-≋ (λ i → one d (f i)) ⟩
    sum (λ i → pick d (sum (f i)))
      ≈⟨ one d (λ i → sum (f i)) ⟩
    pick d (sum (λ i → sum (f i))) ∎
    where
    one : ∀ {p x y} (d : Dec (x ≡ y)) (g : Fin p → Carrier) →
      sum {p} (λ i → pick d (g i)) ≈ pick d (sum g)
    one {p = p} (yes _) g = refl
    one {p = p} (no _)  g = sum-zero p

  pick-cong : ∀ {x y} (d : Dec (x ≡ y)) {a b} → a ≈ b → pick d a ≈ pick d b
  pick-cong (yes _) eq = eq
  pick-cong (no _)  _  = refl

  module At (as : List Carrier) (sep : Sep as) (n : ℕ)
            (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n)
            (enough : 4 * n < length as) (w : Weight (ℕ × ℕ))
            (h v₁ v₂ k u₁ u₂ : ℕ)
            (h≤n : h ≤ n) (v₁≤n : v₁ ≤ n) (v₂≤n : v₂ ≤ n)
            (k≤n : k ≤ n) (u₁≤n : u₁ ≤ n) (u₂≤n : u₂ ≤ n) where

    open module C = Leading.Coefficients R as sep n centre centre≡ enough w
      h v₁ v₂ k u₁ u₂ h≤n v₁≤n v₂≤n k≤n u₁≤n u₂≤n
      using (coefficient; term)
    open Diagonals R
    open Nodes as sep n centre centre≡ enough using (factorˡ; factorʳ; separated)
    open module Filters = Pair.Both R as sep n centre centre≡ enough using (paired)

    -- No node index occurs in this degree.
    degree : ℕ → ℕ → ℕ
    degree g g′ = square-exponent n h v₁ v₂ g k u₁ u₂ g′

    weight : ℕ → ℕ → Carrier
    weight g g′ = entry w (h , k) · inverse w (g , g′)

    summand : Fin (length as) → Fin (length as) → ℕ → ℕ → ℕ → Carrier
    summand i j g g′ e =
      pick (degree g g′ ≟ e)
        (factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j · weight g g′)

    centreSum : (ℕ → ℕ → Carrier) → Carrier
    centreSum f = sum< (suc n) (λ g → sum< (suc n) (λ g′ → f g g′))

    -- One node sum crosses both centre sums.
    pull : ∀ {p} (f : Fin p → ℕ → ℕ → Carrier) →
      sum {p} (λ i → centreSum (f i)) ≈
      centreSum (λ g g′ → sum {p} (λ i → f i g g′))
    pull {p = p} f = begin
      sum (λ i → centreSum (f i))
        ≈⟨ swap {m = suc n} {p = p} (λ i g → sum< (suc n) (f i g)) ⟩
      sum< (suc n) (λ g → sum (λ i → sum< (suc n) (f i g)))
        ≈⟨ sum<-cong {m = suc n} (λ g → swap {m = suc n} {p = p} (λ i g′ → f i g g′)) ⟩
      centreSum (λ g g′ → sum (λ i → f i g g′)) ∎

    -- The separated node product is the paired filter.
    filters : ∀ g g′ →
      sum {length as} (λ i → sum {length as}
        (λ j → factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j))
        ≈ paired h v₁ v₂ g k u₁ u₂ g′
    filters g g′ = separated h v₁ v₂ g k u₁ u₂ g′

    scaled : ∀ g g′ →
      sum {length as} (λ i → sum {length as}
        (λ j → factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j · weight g g′))
        ≈ paired h v₁ v₂ g k u₁ u₂ g′ · weight g g′
    scaled g g′ = begin
      sum (λ i → sum (λ j → left i · right j · wt))
        ≈⟨ sum-cong-≋ (λ i → sym (*-distribʳ-sum wt (λ j → left i · right j))) ⟩
      sum (λ i → sum (λ j → left i · right j) · wt)
        ≈⟨ sym (*-distribʳ-sum wt (λ i → sum (λ j → left i · right j))) ⟩
      sum (λ i → sum (λ j → left i · right j)) · wt
        ≈⟨ *-cong (filters g g′) refl ⟩
      paired h v₁ v₂ g k u₁ u₂ g′ · wt ∎
      where
      left = factorˡ h v₁ v₂ g
      right = factorʳ k u₁ u₂ g′
      wt = weight g g′

    -- Separate the nodes only after the degree test has been taken out.
    at-pair : ∀ e g g′ →
      sum {length as} (λ i → sum {length as} (λ j → summand i j g g′ e)) ≈
      term e g g′
    at-pair e g g′ = begin
      sum (λ i → sum (λ j → summand i j g g′ e))
        ≈⟨ nodes-out (degree g g′ ≟ e)
             (λ i j → factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j · weight g g′) ⟩
      pick (degree g g′ ≟ e)
        (sum (λ i → sum (λ j →
           factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j · weight g g′)))
        ≈⟨ pick-cong (degree g g′ ≟ e) (scaled g g′) ⟩
      pick (degree g g′ ≟ e) (paired h v₁ v₂ g k u₁ u₂ g′ · weight g g′)
        ≈⟨ refl ⟩
      term e g g′ ∎

    labels : ∀ e →
      centreSum (λ g g′ → sum {length as}
        (λ i → sum {length as} (λ j → summand i j g g′ e)))
        ≈ coefficient e
    labels e =
      sum<-cong {m = suc n} (λ g → sum<-cong {m = suc n} (λ g′ → at-pair e g g′))

    -- Both node sums stand outside both centre sums.
    outside : ℕ → Carrier
    outside e =
      sum {length as} (λ i → sum {length as}
        (λ j → centreSum (λ g g′ → summand i j g g′ e)))

    exchanged : ∀ e → outside e ≈ coefficient e
    exchanged e = begin
      outside e
        ≈⟨ sum-cong-≋ (λ i → pull (λ j g g′ → summand i j g g′ e)) ⟩
      sum (λ i → centreSum (λ g g′ → sum (λ j → summand i j g g′ e)))
        ≈⟨ pull (λ i g g′ → sum (λ j → summand i j g g′ e)) ⟩
      centreSum (λ g g′ → sum (λ i → sum (λ j → summand i j g g′ e)))
        ≈⟨ labels e ⟩
      coefficient e ∎
