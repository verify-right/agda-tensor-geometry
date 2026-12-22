{-# OPTIONS --safe --without-K #-}
-- The single-alphabet comparison  W q ∙ W q ≤ price (square C) ∙ W (4q − 3).
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Three inequalities are chained at one centre matrix C = Collapse.At.C of size q = n + 1,
-- with L = length as wires:
--
--   Arithmetic.SquarePowerPrice          W q ∙ W q   ≤ price U
--   Arithmetic.SquareSourceBound         price U     ≤ price (source C)
--   Arithmetic.SquareSourcePrice         price (source C) ≤ price (square C) ∙ W L
--
-- Common context.  The first and second links use an unplaced `price`; the first and third
-- use a placed price on five legs.  Here the placed price is the unplaced one that ignores
-- its placement, `placed y T = price T`, so the three links talk about one function.  Then
-- `kept` of the first and third links is the unplaced `kept` at every placement.
--
-- Hypotheses by link.
--   shared:   `price`, `kept` (all three);  ≤-reflexive, ≤-trans, ∙-mono.
--   power:    `merge-lower` (price S ∙ price T ≤ price (S ⊗ T) at nonzero entries),
--             `W`, `split`, `diagonal-law`.
--   source:   `arch`, `charge`, `group`, `floor`, `lower`, `upper`, `shared`, and
--             `split-zero` (no zero divisors in the five-site weights), `nz` (C h k ≠ 0).
--   price:    `merge-upper` (the reverse inequality), `adj` (Placed.Adjoin: adjoining a
--             singleton leg), and `wire-bound`: the four unit wires at the placement
--             (a, a′, b, b′, O) have price product at most W L.  `wire-bound` is a field,
--             not proved here.
-- The size of the wire alphabet is tied to q by `len : L ≡ 4q − 3`, a hypothesis on the
-- list `as`; Natural arithmetic gives 4q − 3 = 4n + 1 (`four-q-minus-3`).  Positivity of q
-- is automatic (q = n + 1); q = 1 needs no cancellation.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquareSingleAlphabet {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (R : CommutativeRing r ℓ)
  (one≉zero : let open CommutativeRing R using (1#; 0#) renaming (_≈_ to _≈ᴿ_)
              in ¬ (1# ≈ᴿ 0#))
  where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length; _∷_)
open import Data.Nat.Base using (ℕ; suc; _*_; _∸_; _<_; _+_; _^_) renaming (_≤_ to _≤ⁿ_)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using () renaming (_×_ to _×ᵖ_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as E
import Data.Nat.Properties as N
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.SquareWeights R using (Weight)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Tensor)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (power; kron)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using (Restricts)
open import Tensor.Zero (CommutativeRing.commutativeSemiring R) using (IsZero)
open import Arithmetic.CopyRestriction (CommutativeRing.commutativeSemiring R) using (⟨_⟩⊗_)
open import Arithmetic.SquarePairedTarget (CommutativeRing.semiring R) using (U)
open import Arithmetic.SquareAlphabet (CommutativeRing.commutativeSemiring R) using (square)
open import Arithmetic.SquareDiagonalPairs (CommutativeRing.commutativeSemiring R)
  using (pairₐ; pairᵦ)
open import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero
  using (shape5; zip5)
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring R)
  using (module Placed; skip)
import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring R) as Order
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareSourceBound M _≤_ ≤-reflexive ≤-trans ∙-mono R one≉zero as Bound
import Arithmetic.SquarePowerPrice (CommutativeRing.commutativeSemiring R) one≉zero M _≤_ ≤-trans
  as Power
import Arithmetic.SquareSourcePrice (CommutativeRing.commutativeSemiring R) one≉zero as Source

private
  module K = CommutativeRing R

-- 4q − 3 = 4n + 1 for q = n + 1.
four-q-minus-3 : ∀ n → 4 * suc n ∸ 3 ≡ suc (4 * n)
four-q-minus-3 n = E.cong (_∸ 3) (N.*-suc 4 n)

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (price : ∀ {ds} → Tensor ds → Carrier)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
     Restricts S T → ¬ IsZero T → price T ≤ price S)
  (lower : ∀ {ds} (T : Tensor ds) k → ¬ IsZero (power T (suc k)) →
     (suc k × price T) ≤ price (power T (suc k)))
  (upper : ∀ {ds} (T : Tensor ds) k →
     price (power T (suc k)) ≤ (suc k × price T))
  (shared : ∀ {e es} (T : Tensor (e ∷ es)) n →
     price (⟨ (suc n) ^ length es ⟩⊗ T) ≤ (price T ∙ charge (B (length es) n)))
  where

  -- The price that ignores its placement.
  placed : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → Carrier
  placed _ T = price T

  private
    ≤-refl : ∀ {x} → x ≤ x
    ≤-refl = ≤-reflexive refl

    module PB = Bound.Prices arch charge group floor price kept lower upper shared

  module At
    (merge-lower : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y →
      (placed y S ∙ placed y T) ≤ placed y (kron zip5 S T))
    (merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y →
      placed y (kron zip5 S T) ≤ (placed y S ∙ placed y T))
    (adj : Placed.Adjoin _≤_ ≤-refl ≤-trans placed)
    (W : ℕ → Carrier)
    (split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (W m ∙ W n) ≤ W (m * n))
    (diagonal-law : ∀ q → Fin q →
      W (q * q) ≤ (placed (Order.At.sitesLast q) (pairₐ q) ∙ placed (Order.At.sitesLast q) (pairᵦ q)))
    (as : List K.Carrier) (sep : Sep as) (n : ℕ)
    (rr : Fin (length as)) (er : toℕ rr ≡ 2 * n)
    (enough : 4 * n < length as) (w : Weight (ℕ ×ᵖ ℕ))
    (split-zero : ∀ x y → x K.* y K.≈ K.0# → (x K.≈ K.0#) ⊎ (y K.≈ K.0#))
    (h k : Fin (suc n))
    (nz : ¬ (Collapse.At.C as sep n rr er enough w h k K.≈ K.0#))
    (len : length as ≡ 4 * suc n ∸ 3)
    where

    private
      module X = Collapse.At as sep n rr er enough w
      module PW = Power.Prices placed (λ r nzT y → kept r nzT) merge-lower W split diagonal-law
      module SB = PB.At as sep n rr er enough w split-zero h k nz
      module SP = Source.At (suc n) (length as)
      module PS = SP.Prices M _≤_ ≤-refl ≤-trans ∙-mono placed (λ r nzT y → kept r nzT)
                    merge-upper adj

    -- The wires of the source at the placement (a, a′, b, b′, O).
    wire-charge : Carrier
    wire-charge = placed (Order.At.sitesLast (length as)) SP.wire₁ ∙
      (placed (Order.At.sitesLast (length as)) SP.wire₂ ∙
      (placed (Order.At.sitesLast (length as)) SP.wire₃ ∙
       placed (Order.At.sitesLast (length as)) SP.wire₄))

    module Wires (wire-bound : wire-charge ≤ W (length as)) where

      -- W q ∙ W q ≤ price (square C) ∙ W L, with L = length as.
      single-alphabet-L : (W (suc n) ∙ W (suc n)) ≤ (price (square X.C) ∙ W (length as))
      single-alphabet-L = ≤-trans (PW.power-price (s≤s z≤n))
        (≤-trans SB.bound (PS.source-price X.C h k nz rr wire-bound))

      -- W q ∙ W q ≤ price (square C) ∙ W (4q − 3)
      single-alphabet : (W (suc n) ∙ W (suc n)) ≤ (price (square X.C) ∙ W (4 * suc n ∸ 3))
      single-alphabet = E.subst (λ t → (W (suc n) ∙ W (suc n)) ≤ (price (square X.C) ∙ W t))
        len single-alphabet-L
