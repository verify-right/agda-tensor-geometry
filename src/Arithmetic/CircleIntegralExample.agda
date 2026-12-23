{-# OPTIONS --safe --without-K #-}
-- A degenerate inhabitant of Arithmetic.CircleIntegral.CircleIntegral:
-- integrands are rational-valued functions on directions, lengths are ℓ = 0
-- and ∮ is the zero map. It type-checks the interface and the derived
-- theorems; it is NOT an integral (it fails ∮ |⟨e,·⟩| = 4‖e‖ for the true
-- length), so no analytic content is claimed.
module Arithmetic.CircleIntegralExample where

open import Arithmetic.CircleIntegral
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.PolygonWidthIdentity using (h)
open import Arithmetic.ProjectionChain
open import Arithmetic.ProjectionChainExample using (square; zero; one)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as R using (ℚ; ∣_∣)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open Interface ℚ-group ℚ-scaling (λ _ → R.0ℚ)

toy : CircleIntegral
toy = record
  { Integrand = Vec → ℚ
  ; ev = λ f → f
  ; 𝟎 = λ _ → R.0ℚ
  ; _⊕_ = λ f g u → f u R.+ g u
  ; _•_ = λ a f u → a R.* f u
  ; flip = λ f u → f (neg u)
  ; absd = λ e u → ∣ dot u e ∣
  ; lin = λ c u → dot u c
  ; supp = λ P p u → h P p u
  ; ev-𝟎 = λ _ → refl ; ev-⊕ = λ _ _ _ → refl ; ev-• = λ _ _ _ → refl
  ; ev-flip = λ _ _ → refl ; ev-absd = λ _ _ → refl ; ev-lin = λ _ _ → refl
  ; ev-supp = λ _ _ _ → refl
  ; ∮ = λ _ → R.0ℚ
  ; ∮-ext = λ _ → refl ; ∮-add = λ _ _ → refl
  ; ∮-scale = λ a _ → sym (Q.*-zeroʳ a)
  ; ∮-flip = λ _ → refl
  ; ∮-absd = λ _ → sym (Q.*-zeroʳ four)
  }

scaleMul : ScaleMul ℚ-group ℚ-scaling
scaleMul a b x = sym (Q.*-assoc a b x)

open Laws ℚ-distrib scaleMul toy

-- ½ ⊙ ∮ h_square = ½ ⊙ perimeter (both 0 here).
bridge-square : R.½ R.* R.0ℚ ≡ R.½ R.* perF (edges square)
bridge-square = bridge square (zero , zero)

lin-zero : R.0ℚ ≡ R.0ℚ
lin-zero = translation-invariance (one , one)
