{-# OPTIONS --safe --without-K #-}
-- Price of the paired target, at most the price of the five-wire source.
--
-- SquareConcretePreflat.Prices.At.compared is price (U {q}) ≤ price (S C),
-- transported from SquareActionLead.At.leading. SquareSupplyRestriction.At
-- gives Restricts (source C) (S C): identities on the four vertex legs and
-- the wire selector of SquareWireSupply.supply on the centre leg. Applying
-- SquarePreflatBound.Prices.kept to that restriction, under a witness that
-- S C is not the zero tensor, gives price (S C) ≤ price (source C). Chaining
-- the two inequalities by ≤-trans gives the bound below.
--
-- The source is not factored here: no wire law, no price law and no
-- logarithmic normalization are used. The nonzero witness for S C is
-- SquareSupplyAlive.Alive.alive, applied to an entry of C apart from zero;
-- that apartness is kept as a hypothesis of `At`, since the five-site weight
-- matrix supplied by callers need not come with a proved nonzero entry.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- The citation identifies the square. The price theorem is not claimed.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquareSourceBound {c e o} (M : CommutativeMonoid c e)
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
open import Data.Nat.Base using (ℕ; suc; _*_; _<_; _^_)
open import Data.Product.Base using () renaming (_×_ to _×ᵖ_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.SquareWeights R using (Weight)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R)
  using (Tensor)
open import Arithmetic.SquarePairedTarget (CommutativeRing.semiring R)
  using (U)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (power)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R)
  using (Restricts)
open import Tensor.Zero (CommutativeRing.commutativeSemiring R) using (IsZero)
open import Arithmetic.CopyRestriction
  (CommutativeRing.commutativeSemiring R) using (⟨_⟩⊗_)
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareConcretePreflat M _≤_ ≤-reflexive ≤-trans ∙-mono R
  one≉zero as CP
import Arithmetic.SquareSupplyAlive (CommutativeRing.commutativeSemiring R)
  as SupplyAlive
import Arithmetic.SquareSupplyRestriction
  (CommutativeRing.commutativeSemiring R) as SupplyRestriction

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
  where

  private
    module CPP = CP.Prices arch charge group floor price kept lower upper shared

  -- The nonzero witness `nz` is kept as an explicit hypothesis: the
  -- five-site weight matrix `w` need not come with a proved nonzero entry.
  module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
            (rr : Fin (length as)) (er : toℕ rr ≡ 2 * n)
            (enough : 4 * n < length as) (w : Weight (ℕ ×ᵖ ℕ))
            (split : ∀ x y → x K.* y K.≈ K.0# →
              (x K.≈ K.0#) ⊎ (y K.≈ K.0#))
            (h k : Fin (suc n)) (nz : ¬ (Collapse.At.C as sep n rr er enough w h k K.≈ K.0#))
    where

    private
      module X = Collapse.At as sep n rr er enough w
      module CPA = CPP.At as sep n rr er enough w split
    open X using (q; C; S)
    open SupplyRestriction.At q (length as) using (source; supply-restricts)
    open SupplyAlive.Alive q (length as) using (alive)

    not-zero : ¬ IsZero (S C)
    not-zero = alive C h k rr nz

    price-kept : price (S C) ≤ price (source C)
    price-kept = kept (supply-restricts C) not-zero

    bound : price (U {q}) ≤ price (source C)
    bound = ≤-trans CPA.compared price-kept
