{-# OPTIONS --safe --without-K #-}
-- A true comparison gives a represented row. A refutation with the
-- opposite query adjoined gives a catalyst that dominates the unit.
module Algebra.PolyCertDischarge where

open import Algebra.Bundles using (CommutativeSemiring)
import Algebra.GrothendieckRing as GR
open import Algebra.PolyCertEval using (Rep; rep; ι-sub; Bridge; bridgeOf; bridge-catalyst; bridge-works)
open import Algebra.PolyCertSigned using (bridge-lower)
open import Algebra.StrassenPreorder using (IsStrassenPreorder)
open import Data.Nat.Base using (suc; s≤s; z≤n)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.Core using (Rel)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
         {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′} (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S

  rep-row : ∀ {L Z} → Z ≲ L → Rep R S (GR._+ᴳ_ R (GR.ι R L) (GR.-ᴳ_ R (GR.ι R Z)))
  rep-row {L} {Z} h with bounded Z
  ... | z , bound = rep L Z z h bound (ι-sub R S L Z)

  module _ {I : Set} (x : I → GR.G R)
           (x-ι : ∀ i → Σ Carrier λ v → GR._≈ᴳ_ R (x i) (GR.ι R v))
           (zero-least : ∀ a → 0# ≲ a) where

    -- The natural upper bound for the buffer may be zero. Increase
    -- just this bound, retaining the same semiring identity and slack.
    discharge : ∀ {U V w} → Bridge R S x x-ι U V w → 1# ≲ U →
      Σ Carrier λ k → (1# ≲ k) × ((V * k) ≲ (U * k))
    discharge {U} {V} {w} B u with bounded V
    ... | v , bound =
      bridge-catalyst R S x x-ι zero-least B′ v u bound ,
      bridge-lower R S x x-ι zero-least B′ v u bound (s≤s z≤n) ,
      bridge-works R S x x-ι zero-least B′ v u bound
      where
      open Bridge B
      B′ : Bridge R S x x-ι U V w
      B′ = bridgeOf H L Z s Z≲L eq (suc zB) (≲-trans Zs≲ (natCast-monotone (n≤1+n zB)))
