{-# OPTIONS --safe --without-K #-}
-- Interface check for Arithmetic.FiniteHullBound with the zero price and
-- zero width on three sites. A one-leaf tree is valid because a single site
-- of zero width has e = 0 (point-leaf). This exercises degenerate leaves
-- only; no join witness is built here (see CutStepExample for one cut).
module Arithmetic.FiniteHullBoundExample where

open import Arithmetic.FiniteHullBound {3} using (module Over)
open import Data.Fin.Base using (Fin; zero)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∩_; _∪_; Nonempty; _⊆_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

private
  δ₀ w₀ : Subset 3 → ℚ
  δ₀ _ = 0ℚ
  w₀ _ = 0ℚ

  module O = Over δ₀ (λ _ _ _ → Q.≤-refl) (λ _ → refl) (λ _ _ → Q.≤-refl)
    (λ B _ x y h → Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ x)))
      (Q.≤-trans h (Q.≤-reflexive (Q.+-identityʳ y)))) w₀

  region : O.Tree ⊤ → Subset 3
  region _ = ⁅ zero ⁆

  open O.Local region

  single : Valid (O.leaf tt)
  single = vleaf tt (O.point-leaf {⁅ zero ⁆} {zero} refl refl)

nonneg-single : 0ℚ ≤ O.St.e (region (O.leaf tt))
nonneg-single = nonneg single
