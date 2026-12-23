{-# OPTIONS --safe --without-K #-}
-- Componentwise minima of peak/retention profiles are not achievable bounds.
--
-- Algebra.ResourceComposition composes profiles by (p,r);(q,s) = (max p (r+q), r+s) in the
-- (peak, retain) components.  Take alternatives a = (5,0) and b = (4,4) followed by c = (3,0).
-- The componentwise minimum of a and b is (4,0), and (4,0);c = (4,0), but a;c = (5,0) and
-- b;c = (7,4): neither alternative followed by c attains peak 4.  So alternatives must be kept
-- as a list of candidates (or an achievable-bound predicate), not collapsed to a minimum
-- before composition.  Composition itself is monotone (`∙-mono-peak`, `∙-mono-retain`).
module Algebra.ProfileMinRegression where

open import Data.Nat.Base using (ℕ; _+_; _⊔_; _⊓_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.ResourceComposition

-- A profile with the given peak and retention; other components are neutral.
pr : ℕ → ℕ → Profile
pr p r = profile 0 p r 0 1

-- Componentwise minimum of (peak, retain).
pmin : Profile → Profile → Profile
pmin f g = pr (peak f ⊓ peak g) (retain f ⊓ retain g)

a b c : Profile
a = pr 5 0
b = pr 4 4
c = pr 3 0

-- Monotonicity of sequential composition in each argument.
∙-mono-peak : ∀ {f f′ g g′} → peak f ≤ peak f′ → retain f ≤ retain f′ → peak g ≤ peak g′ →
  peak (f ∙ g) ≤ peak (f′ ∙ g′)
∙-mono-peak pf rf pg = NP.⊔-mono-≤ pf (NP.+-mono-≤ rf pg)

∙-mono-retain : ∀ {f f′ g g′} → retain f ≤ retain f′ → retain g ≤ retain g′ →
  retain (f ∙ g) ≤ retain (f′ ∙ g′)
∙-mono-retain = NP.+-mono-≤

a∙c : peak (a ∙ c) ≡ 5 × retain (a ∙ c) ≡ 0
a∙c = refl , refl

b∙c : peak (b ∙ c) ≡ 7 × retain (b ∙ c) ≡ 4
b∙c = refl , refl

min∙c : peak (pmin a b ∙ c) ≡ 4 × retain (pmin a b ∙ c) ≡ 0
min∙c = refl , refl

-- Neither alternative followed by c is within peak 4, although the minimum is.
a∙c-not-4 : ¬ (peak (a ∙ c) ≤ 4)
a∙c-not-4 (s≤s (s≤s (s≤s (s≤s ()))))

b∙c-not-4 : ¬ (peak (b ∙ c) ≤ 4)
b∙c-not-4 (s≤s (s≤s (s≤s (s≤s ()))))

min-not-achieved : ∀ {g} → g ≡ a ⊎ g ≡ b → ¬ (peak (g ∙ c) ≤ 4 × retain (g ∙ c) ≤ 0)
min-not-achieved (inj₁ refl) (p , _) = a∙c-not-4 p
min-not-achieved (inj₂ refl) (p , _) = b∙c-not-4 p
