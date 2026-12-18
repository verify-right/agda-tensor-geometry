{-# OPTIONS --safe --without-K #-}
-- Composition laws for resource profiles: each component composes by its own law.
--
-- A stage of a computation carries a profile with five numbers:
--     work    sequential operation count
--     peak    maximum live memory during the stage
--     retain  memory still live when the stage returns (retention accumulates along a composition:
--             the conservative model, in which no stage's output is freed early)
--     err     error bound contributed by the stage
--     lip     Lipschitz constant: how much the stage amplifies an incoming error
-- Running f and then g composes them, and the four laws are genuinely different:
--     work   adds                     work f + work g                      (`work-∙`)
--     peak   takes a maximum, offset by what the first stage keeps live
--                                     peak f ⊔ (retain f + peak g)         (`peak-∙`)
--     err    is affine in the incoming error
--                                     lip g · err f + err g                (`err-∙`)
--     lip    multiplies               lip g · lip f                        (`lip-∙`)
-- Assuming all of these were additive would overestimate memory (`peak-≤-sum` shows the additive bound
-- is only an upper bound) and underestimate error whenever a stage amplifies (lip > 1).
-- Composition is associative in every component (`∙-assoc`), using that addition distributes over the
-- maximum. Associativity forces the retention model: if `retain (f ∙ g)` were `retain g`, that is if the
-- first stage's output were assumed freed, then `(f ∙ g) ∙ h` would charge h only `retain g` while
-- `f ∙ (g ∙ h)` charges it `retain f + retain g`, and the two bracketings would disagree. Accumulating
-- retention is the choice that makes the bound independent of how the stages are grouped. The identity profile is a left unit unconditionally (`∙-identityˡ`) but a right unit only for
-- profiles satisfying the invariant retain ≤ peak (`∙-identityʳ`): a stage cannot keep live more than it
-- ever held. So the profiles with that invariant form a monoid, and the invariant is not decoration.
-- The model is deliberately coarse: it bounds resources, and says nothing about correctness of the stages.
module Algebra.ResourceComposition where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _⊔_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

private
  cong₅ : ∀ {A : Set} {a b c d e a′ b′ c′ d′ e′ : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ → A) →
          a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → e ≡ e′ → f a b c d e ≡ f a′ b′ c′ d′ e′
  cong₅ f PE.refl PE.refl PE.refl PE.refl PE.refl = PE.refl

record Profile : Set where
  constructor profile
  field
    work   : ℕ
    peak   : ℕ
    retain : ℕ
    err    : ℕ
    lip    : ℕ

open Profile public

-- Run f, then g.
infixl 6 _∙_
_∙_ : Profile → Profile → Profile
f ∙ g = profile (work f + work g)
                (peak f ⊔ (retain f + peak g))
                (retain f + retain g)
                (lip g * err f + err g)
                (lip g * lip f)

id : Profile
id = profile 0 0 0 0 1

------------------------------------------------------------------------
-- The four laws, stated separately

work-∙ : ∀ f g → work (f ∙ g) ≡ work f + work g
work-∙ f g = PE.refl

retain-∙ : ∀ f g → retain (f ∙ g) ≡ retain f + retain g
retain-∙ f g = PE.refl

peak-∙ : ∀ f g → peak (f ∙ g) ≡ peak f ⊔ (retain f + peak g)
peak-∙ f g = PE.refl

err-∙ : ∀ f g → err (f ∙ g) ≡ lip g * err f + err g
err-∙ f g = PE.refl

lip-∙ : ∀ f g → lip (f ∙ g) ≡ lip g * lip f
lip-∙ f g = PE.refl

-- Memory is not additive: the additive estimate is an upper bound, usually strict.
peak-≤-sum : ∀ f g → peak (f ∙ g) ≤ₙ peak f + (retain f + peak g)
peak-≤-sum f g = NP.⊔-lub (NP.m≤m+n (peak f) (retain f + peak g)) (NP.m≤n+m (retain f + peak g) (peak f))

------------------------------------------------------------------------
-- Associativity and units

private
  +-distribˡ-⊔ : ∀ a x y → a + (x ⊔ y) ≡ (a + x) ⊔ (a + y)
  +-distribˡ-⊔ zero x y = PE.refl
  +-distribˡ-⊔ (suc a) x y = PE.cong suc (+-distribˡ-⊔ a x y)

∙-assoc : ∀ f g h → (f ∙ g) ∙ h ≡ f ∙ (g ∙ h)
∙-assoc f g h = cong₅ profile w p r e l
  where
  w : work f + work g + work h ≡ work f + (work g + work h)
  w = NP.+-assoc (work f) (work g) (work h)
  r : (retain f + retain g) + retain h ≡ retain f + (retain g + retain h)
  r = NP.+-assoc (retain f) (retain g) (retain h)
  p : (peak f ⊔ (retain f + peak g)) ⊔ ((retain f + retain g) + peak h)
      ≡ peak f ⊔ (retain f + (peak g ⊔ (retain g + peak h)))
  p = PE.trans (NP.⊔-assoc (peak f) (retain f + peak g) ((retain f + retain g) + peak h))
        (PE.cong (peak f ⊔_) (PE.sym (PE.trans (+-distribˡ-⊔ (retain f) (peak g) (retain g + peak h))
          (PE.cong ((retain f + peak g) ⊔_) (PE.sym (NP.+-assoc (retain f) (retain g) (peak h)))))))
  e : lip h * (lip g * err f + err g) + err h ≡ lip h * lip g * err f + (lip h * err g + err h)
  e = PE.trans (PE.cong (_+ err h) (NP.*-distribˡ-+ (lip h) (lip g * err f) (err g)))
        (PE.trans (NP.+-assoc (lip h * (lip g * err f)) (lip h * err g) (err h))
          (PE.cong (_+ (lip h * err g + err h)) (PE.sym (NP.*-assoc (lip h) (lip g) (err f)))))
  l : lip h * (lip g * lip f) ≡ lip h * lip g * lip f
  l = PE.sym (NP.*-assoc (lip h) (lip g) (lip f))

∙-identityˡ : ∀ f → id ∙ f ≡ f
∙-identityˡ f = cong₅ profile PE.refl PE.refl PE.refl e l
  where
  e : lip f * 0 + err f ≡ err f
  e = PE.trans (PE.cong (_+ err f) (NP.*-zeroʳ (lip f))) (NP.+-identityˡ (err f))
  l : lip f * 1 ≡ lip f
  l = NP.*-identityʳ (lip f)

-- Needs the invariant retain ≤ peak.
∙-identityʳ : ∀ f → retain f ≤ₙ peak f → f ∙ id ≡ f
∙-identityʳ f r≤p = cong₅ profile w p (NP.+-identityʳ (retain f)) e l
  where
  w : work f + 0 ≡ work f
  w = NP.+-identityʳ (work f)
  p : peak f ⊔ (retain f + 0) ≡ peak f
  p = PE.trans (PE.cong (peak f ⊔_) (NP.+-identityʳ (retain f))) (NP.m≥n⇒m⊔n≡m r≤p)
  e : 1 * err f + 0 ≡ err f
  e = PE.trans (NP.+-identityʳ (1 * err f)) (NP.*-identityˡ (err f))
  l : 1 * lip f ≡ lip f
  l = NP.*-identityˡ (lip f)
