{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- Normalized prices on a fixed positive number of legs. The ordinary
-- addition bound is the only sum hypothesis. No cancellation of tensor
-- entries, decision of zero, or division of prices is needed here.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.DirectSumAdditivity {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where
open import Data.Nat.Base as N using (suc)
open import Data.List.Base using (length; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
open import Tensor.Finite K using (Tensor)
open import Tensor.Legwise using (Zip; leg; module Ops)
open Ops K using (direct)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized)
open import Arithmetic.NormalizedSum K V _≤_ ref chain anti mono using (module Binary)
open import Arithmetic.LinearOverhead +-commutativeMonoid _≤_ ref chain mono using (Archimedean)
open import Arithmetic.WordPriceUpper K V _≤_ ref chain anti mono using (module Upper)
open import Arithmetic.DegreeScatter K using (module Groups)

module Prices {arity} (P : Normalized arity) (step : Binary.Step P) where
  open Normalized P
  module _ {d e ds es fs} (z : Zip N._+_ ds es fs)
    (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es))
    (legs : length (d ∷ ds) E.≡ arity) where
    private
      module G = Groups z S T
      module U = Upper P step z S T legs
      module A = U.Assembly G.padded G.pad G.assemble

    upper : ∀ n → (price (direct (leg z) S T) ^ n) ≤
      (suc (n N.* 2) × ((price S + price T) ^ n))
    upper = A.upper

    additive : Archimedean →
      (∀ a b n → 1 N.≤ n → (a ^ n) ≤ (b ^ n) → a ≤ b) →
      price (direct (leg z) S T) ≈ price S + price T
    additive = A.additive
