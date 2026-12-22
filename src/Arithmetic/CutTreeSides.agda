{-# OPTIONS --safe --without-K #-}
-- The open sides of Z lie in the closed sides of the cut.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9: Y± ⊆ Z±.
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- With Y± = (Z ∩ open side±) ∪ E (Arithmetic.CutTreeMeasure) and
-- Z± = (Z ∩ H±) ∪ C (Arithmetic.CutMasks), Y± ⊆ Z± holds whenever the
-- seam extremes E lie in the seam K = Z⁺ ∩ Z⁻.
module Arithmetic.CutTreeSides where

open import Arithmetic.CutMasks
open import Arithmetic.CutTreeMeasure
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties
  using (p∩q⊆p; p∩q⊆q; p⊆p∪q; q⊆p∪q; x∈p∩q⁺; x∈p∪q⁻; ⊆-trans)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Vec.Base using (Vec; []; _∷_; map; here; there)
open import Data.Empty using (⊥-elim)

private
  variable
    n : ℕ

open⁺-⊆-H⁺ : (ss : Vec Sign n) (Z : Subset n) → open⁺ ss Z ⊆ H⁺ ss
open⁺-⊆-H⁺ ss Z x∈ = go ss (p∩q⊆q Z _ x∈)
  where
  go : ∀ {m} (ss : Vec Sign m) {x} → x ∈ map (isSide ⊕) ss → x ∈ H⁺ ss
  go (⊕ ∷ ss) here = here
  go (t ∷ ss) (there x) = there (go ss x)

open⁻-⊆-H⁻ : (ss : Vec Sign n) (Z : Subset n) → open⁻ ss Z ⊆ H⁻ ss
open⁻-⊆-H⁻ ss Z x∈ = go ss (p∩q⊆q Z _ x∈)
  where
  go : ∀ {m} (ss : Vec Sign m) {x} → x ∈ map (isSide ⊖) ss → x ∈ H⁻ ss
  go (⊖ ∷ ss) here = here
  go (t ∷ ss) (there x) = there (go ss x)

-- Y⁺ ⊆ Z⁺ and Y⁻ ⊆ Z⁻ when E ⊆ K.
Y⁺-⊆ : (ss : Vec Sign n) (Z C E : Subset n) → E ⊆ meet ss Z C → Y⁺ ss Z E ⊆ closedSide⁺ ss Z C
Y⁺-⊆ ss Z C E E⊆K x∈ = [ (λ o → p⊆p∪q C (x∈p∩q⁺ (p∩q⊆p Z _ o , open⁺-⊆-H⁺ ss Z o)))
                       , (λ e → p∩q⊆p _ _ (E⊆K e)) ] (x∈p∪q⁻ _ _ x∈)

Y⁻-⊆ : (ss : Vec Sign n) (Z C E : Subset n) → E ⊆ meet ss Z C → Y⁻ ss Z E ⊆ closedSide⁻ ss Z C
Y⁻-⊆ ss Z C E E⊆K x∈ = [ (λ o → p⊆p∪q C (x∈p∩q⁺ (p∩q⊆p Z _ o , open⁻-⊆-H⁻ ss Z o)))
                       , (λ e → p∩q⊆q _ _ (E⊆K e)) ] (x∈p∪q⁻ _ _ x∈)
