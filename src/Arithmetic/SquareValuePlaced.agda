{-# OPTIONS --safe --without-K #-}
-- price (square C) = W q for every q × q matrix C with an entrywise inverse.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Lower bound  W q ≤ price (square C)    `Arithmetic.SquareAlphabetLift` (P8).
-- Upper bound  price (square C) ≤ W q    `Arithmetic.SquareUpperPlaced`  (P7),
--   at the nonzero tensor `square C` (`Arithmetic.SquareValue.Value.alive`).
-- The two bounds combine by antisymmetry of ≤ on Carrier; `exact` of SquareValue is not
-- instantiated, because its `erase` has no nonzero argument.
--
-- Derived:  nonzero `square C`, both bounds, the equality.
-- Interface fields, none proved here:
--   price laws   `kept`, `lower`, `upper`, `shared`, `respect`, with the Archimedean order
--                `arch`, the grouped charge (`group`, `floor`) and `antisym`;
--   placement    `merge-lower`, `merge-upper`, `adj`, `diagonal-law`;
--   front        price T ≤ price (extend T) for nonzero T (P7);
--   wire value   `split` (W m ∙ W n ≤ W (m n)), `wire-bound` (alphabet 4q − 3), `bound4`
--                (the four wires of the radial star at q), and for L n = W (n + 1)
--                `wgroup`, `mono`, `cancel`;
--   alphabet     `as`, `sep`, `len`, `split-zero`.
-- Nothing is assumed about W beyond these laws.  Monotonicity is only the nonzero-free
-- `mono` on W ∘ suc, i.e. on positive arguments; it is not extended to W 0.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquareValuePlaced {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (R : CommutativeRing r ℓ)
  (one≉zero : let open CommutativeRing R using (1#; 0#) renaming (_≈_ to _≈ᴿ_)
              in ¬ (1# ≈ᴿ 0#))
  (antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; length; _∷_)
open import Data.Nat.Base using (ℕ; suc; _*_; _∸_; _^_; s≤s; z≤n) renaming (_≤_ to _≤ⁿ_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Tensor; _≈ᵗ_)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (power; kron)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using (Restricts)
open import Tensor.Zero (CommutativeRing.commutativeSemiring R) using (IsZero)
open import Arithmetic.StarRestriction (CommutativeRing.commutativeSemiring R) using (extend)
open import Arithmetic.CopyRestriction (CommutativeRing.commutativeSemiring R) using (⟨_⟩⊗_)
open import Arithmetic.SquareAlphabet (CommutativeRing.commutativeSemiring R) using (square)
open import Arithmetic.SquareDiagonalPairs (CommutativeRing.commutativeSemiring R)
  using (pairₐ; pairᵦ)
open import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero
  using (shape5; zip5)
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring R)
  using (module Placed)
import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring R) as Order
import Arithmetic.SquareValue M _≤_ ≤-reflexive ≤-trans ∙-mono as V
import Arithmetic.SquareAlphabetLift M _≤_ ≤-reflexive ≤-trans ∙-mono R one≉zero as Lift
import Arithmetic.SquareUpperPlaced (CommutativeRing.commutativeSemiring R) one≉zero M _≤_
  (≤-reflexive (CommutativeMonoid.refl M)) ≤-trans ∙-mono as Upper

private
  module K = CommutativeRing R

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
  (respect : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → price S ≤ price T)
  (front : ∀ {ds} (T : Tensor ds) → ¬ IsZero T → price T ≤ price (extend T))
  where

  private module PL = Lift.Prices arch charge group floor price kept lower upper shared respect

  module At
    (merge-lower : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y → (price S ∙ price T) ≤ price (kron zip5 S T))
    (merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y → price (kron zip5 S T) ≤ (price S ∙ price T))
    (adj : Placed.Adjoin _≤_ (≤-reflexive (CommutativeMonoid.refl M)) ≤-trans (λ _ T → price T))
    (W : ℕ → Carrier)
    (split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (W m ∙ W n) ≤ W (m * n))
    (diagonal-law : ∀ q → Fin q →
      W (q * q) ≤ (price (pairₐ q) ∙ price (pairᵦ q)))
    (as : ℕ → List K.Carrier) (sep : ∀ n → Sep (as n))
    (len : ∀ n → length (as n) ≡ 4 * suc n ∸ 3)
    (split-zero : ∀ x y → x K.* y K.≈ K.0# → (x K.≈ K.0#) ⊎ (y K.≈ K.0#))
    where

    private
      module LA = PL.At merge-lower merge-upper (Placed.Adjoin.end4 adj) W split diagonal-law as sep len split-zero
      module UP = Upper.Prices price kept front
        (λ S T is js nzS nzT → merge-upper S T is js nzS nzT (Order.At.sitesLast 1)) W

    -- Hypotheses on the wire values.
    module Wires
      (wire-bound : ∀ n → LA.wire-charge n ≤ W (length (as n)))
      (bound4 : ∀ q → 1 ≤ⁿ q → UP.At.wire-charge q ≤ W q)
      (wgroup : Grouping (λ k → W (suc k)))
      (mono : ∀ {i j} → i ≤ⁿ j → W (suc i) ≤ W (suc j))
      (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b)
      where

      private
        module LF = LA.Compare wire-bound
        module LL = LF.Lifted wgroup mono cancel
        module Val = V.Value (λ k → W (suc k)) wgroup mono arch cancel
          (CommutativeRing.commutativeSemiring R)

      -- price (square C) ≤ W q.
      upper-bound : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) → price (square C) ≤ W (suc n)
      upper-bound n C D inv =
        UP.At.upper (suc n) (s≤s z≤n) (bound4 (suc n) (s≤s z≤n)) (square C)
          (Val.alive one≉zero (s≤s z≤n) C D inv)

      -- W q ≤ price (square C).
      lower-bound : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) → W (suc n) ≤ price (square C)
      lower-bound = LL.lifted

      -- The value of the square tensor.
      value : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) → price (square C) ≈ W (suc n)
      value n C D inv = antisym (upper-bound n C D inv) (lower-bound n C D inv)
