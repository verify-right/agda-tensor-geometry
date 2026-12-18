{-# OPTIONS --safe --without-K #-}
-- A three-stage pipeline, costed.
--
-- Stage f: 100 operations, peak 50, retains 10, exact (err 0), non-amplifying (lip 1).
-- Stage g: 20 operations, peak 5, retains 2, err 3, lip 2.
-- Stage h: 7 operations, peak 40, retains 1, err 1, lip 1.
-- Work adds to 127. Peak: f ∙ g gives max(50, 10 + 5) = 50, and h then runs with 10 + 2 retained, giving
-- max(50, 12 + 40) = 52 — well below the additive estimate 50 + 10 + 2 + 40 = 102. The error is
-- 2·0 + 3 = 3 after f ∙ g and 1·3 + 1 = 4 after h: g's amplification applies only to errors already
-- present, which is why error is not additive either.
module Presentation.ResourceExample where

open import Data.Nat.Base as ℕ using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.ResourceComposition using (Profile; profile; _∙_; work; peak; retain; err; lip; id; ∙-identityˡ)

f g h : Profile
f = profile 100 50 10 0 1
g = profile 20 5 2 3 2
h = profile 7 40 1 1 1

pipeline : Profile
pipeline = f ∙ g ∙ h

total-work : work pipeline ≡ 127
total-work = refl

total-peak : peak pipeline ≡ 52
total-peak = refl

total-retain : retain pipeline ≡ 13
total-retain = refl

total-err : err pipeline ≡ 4
total-err = refl

total-lip : lip pipeline ≡ 2
total-lip = refl

-- The additive memory estimate is strictly larger than the true peak.
additive-estimate : 50 ℕ.+ (10 ℕ.+ (2 ℕ.+ 40)) ≡ 102
additive-estimate = refl

-- The identity stage changes nothing on the left.
left-unit : id ∙ f ≡ f
left-unit = ∙-identityˡ f
