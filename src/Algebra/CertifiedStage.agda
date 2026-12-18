{-# OPTIONS --safe --without-K #-}
-- Correctness and cost certificates that compose: a stage with an invariant and a profile.
--
-- A stage from a to b carries a function, an input invariant, an output invariant, a proof that the
-- function maps inputs satisfying the first to outputs satisfying the second, and a resource profile
-- (`Algebra.ResourceComposition`). This is the correctness half that `Algebra.CertifiedChain` leaves out:
--     `_>>>_`     composition: the output invariant of the first stage must imply the input invariant of
--                 the second (`bridge`); the composite's function is the composite function, its profile is
--                 the composed profile, and its preservation proof is built from the two;
--     `idS`       the identity stage with the identity profile;
--     `>>>-fun`, `>>>-profile`   the composite function and profile are exactly the composites, by
--                 definition, so correctness and cost cannot drift apart under composition;
--     `>>>-assoc-profile`        regrouping leaves the profile unchanged, from `∙-assoc`.
-- Scope. The profile is an accounting object attached to the stage, not measured from f. That f really
-- runs within its profile is a hypothesis about f, supplied with the stage; this module proves only
-- that the hypotheses compose.
module Algebra.CertifiedStage where

open import Level using (_⊔_)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.ResourceComposition using (Profile; _∙_; ∙-assoc) renaming (id to idP)

record Stage {a b ℓ} (A : Set a) (B : Set b) (PreA : A → Set ℓ) (PostB : B → Set ℓ) : Set (a ⊔ b ⊔ ℓ) where
  constructor stage
  field
    fun      : A → B
    preserve : ∀ x → PreA x → PostB (fun x)
    profile  : Profile

open Stage public

infixr 5 _>>>_
_>>>_ : ∀ {a b c ℓ} {A : Set a} {B : Set b} {C : Set c}
          {PA : A → Set ℓ} {PB : B → Set ℓ} {PC : C → Set ℓ} →
        Stage A B PA PB → Stage B C PB PC → Stage A C PA PC
f >>> g = stage (fun g ∘ fun f) (λ x p → preserve g (fun f x) (preserve f x p)) (profile f ∙ profile g)

idS : ∀ {a ℓ} {A : Set a} {P : A → Set ℓ} → Stage A A P P
idS = stage id (λ _ p → p) idP

-- A stage whose postcondition is weaker than its precondition can follow it: invariants may be relaxed
-- along the bridge.
weaken : ∀ {a b ℓ} {A : Set a} {B : Set b} {PA : A → Set ℓ} {PB PB′ : B → Set ℓ} →
         (∀ y → PB y → PB′ y) → Stage A B PA PB → Stage A B PA PB′
weaken w s = stage (fun s) (λ x p → w _ (preserve s x p)) (profile s)

>>>-fun : ∀ {a b c ℓ} {A : Set a} {B : Set b} {C : Set c}
            {PA : A → Set ℓ} {PB : B → Set ℓ} {PC : C → Set ℓ}
            (f : Stage A B PA PB) (g : Stage B C PB PC) x → fun (f >>> g) x ≡ fun g (fun f x)
>>>-fun f g x = PE.refl

>>>-profile : ∀ {a b c ℓ} {A : Set a} {B : Set b} {C : Set c}
                {PA : A → Set ℓ} {PB : B → Set ℓ} {PC : C → Set ℓ}
                (f : Stage A B PA PB) (g : Stage B C PB PC) → profile (f >>> g) ≡ profile f ∙ profile g
>>>-profile f g = PE.refl

>>>-assoc-profile : ∀ {a b c d ℓ} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
                      {PA : A → Set ℓ} {PB : B → Set ℓ} {PC : C → Set ℓ} {PD : D → Set ℓ}
                      (f : Stage A B PA PB) (g : Stage B C PB PC) (h : Stage C D PC PD) →
                    profile ((f >>> g) >>> h) ≡ profile (f >>> (g >>> h))
>>>-assoc-profile f g h = ∙-assoc (profile f) (profile g) (profile h)

>>>-assoc-fun : ∀ {a b c d ℓ} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
                  {PA : A → Set ℓ} {PB : B → Set ℓ} {PC : C → Set ℓ} {PD : D → Set ℓ}
                  (f : Stage A B PA PB) (g : Stage B C PB PC) (h : Stage C D PC PD) x →
                fun ((f >>> g) >>> h) x ≡ fun (f >>> (g >>> h)) x
>>>-assoc-fun f g h x = PE.refl

------------------------------------------------------------------------
-- Executable example: a two-stage numeric pipeline

open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Nat.Properties using (+-mono-≤; *-monoʳ-≤)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)

private
  -- stage 1: double, with the invariant "x ≤ 10" becoming "y ≤ 20"
  dbl : Stage ℕ ℕ (λ x → x ≤ 10) (λ y → y ≤ 20)
  dbl = stage (λ x → x + x) (λ x p → +-mono-≤ p p) (Algebra.ResourceComposition.profile 1 1 0 0 2)

  -- stage 2: add one, with "y ≤ 20" becoming "z ≤ 21"
  inc : Stage ℕ ℕ (λ y → y ≤ 20) (λ z → z ≤ 21)
  inc = stage suc (λ y p → s≤s p) (Algebra.ResourceComposition.profile 1 1 0 0 1)

  both : Stage ℕ ℕ (λ x → x ≤ 10) (λ z → z ≤ 21)
  both = dbl >>> inc

  -- Correctness: on 7, the pipeline gives 15, and its profile has work 2.
  both-value : fun both 7 ≡ 15
  both-value = PE.refl

  both-work : Profile.work (profile both) ≡ 2
  both-work = PE.refl
