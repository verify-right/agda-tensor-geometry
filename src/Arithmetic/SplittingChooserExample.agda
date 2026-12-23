{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.SplittingChooser (types only).
module Arithmetic.SplittingChooserExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutTree
open import Arithmetic.SplittingChooser
open import Data.Fin.Subset using (Subset; ∣_∣)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Data.Maybe.Base as Maybe
open import Data.Vec.Base using (Vec)

-- Under the hypotheses of Lemma A.7(a) the chooser answers `just`.
chooser-total : ∀ {n} (pts : Vec Point n) (Z : Subset n) →
  Injective-on pts Z → 4 ≤ ∣ Z ∣ → NonCollinear pts Z →
  Σ (SplitWitness pts Z) λ w → choose pts Z ≡ Maybe.just w
chooser-total pts Z inj c4 nc = choose-complete pts Z (split-complete pts Z inj c4 nc)
