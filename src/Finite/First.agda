{-# OPTIONS --safe --without-K #-}
-- The first element of a finite decidable subset.
--
-- `first f` is the least y : Fin m with f y = true, if any. Downstream only
-- extensional invariance (`first-cong`), soundness and completeness are used.
module Finite.First where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing; map)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

step : ∀ {m} → Bool → Maybe (Fin m) → Maybe (Fin (suc m))
step true  _ = just fz
step false r = map fs r

first : ∀ {m} → (Fin m → Bool) → Maybe (Fin m)
first {zero}  f = nothing
first {suc m} f = step (f fz) (first (λ y → f (fs y)))

first-cong : ∀ {m} {f g : Fin m → Bool} → (∀ y → f y ≡ g y) → first f ≡ first g
first-cong {zero}  e = refl
first-cong {suc m} e = cong₂ step (e fz) (first-cong (λ y → e (fs y)))

step-sound : ∀ {m} b (r : Maybe (Fin m)) {y} → step b r ≡ just y →
  (b ≡ true × y ≡ fz) ⊎ (b ≡ false × Σ (Fin m) (λ z → r ≡ just z × y ≡ fs z))
step-sound true  r refl = inj₁ (refl , refl)
step-sound false nothing ()
step-sound false (just z) refl = inj₂ (refl , z , refl , refl)

-- A found element satisfies the predicate.
first-sound : ∀ {m} (f : Fin m → Bool) {y} → first f ≡ just y → f y ≡ true
first-sound {suc m} f {y} eq with step-sound (f fz) _ eq
... | inj₁ (b , refl) = b
... | inj₂ (_ , z , r , refl) = first-sound (λ y → f (fs y)) r

-- If some element satisfies the predicate, one is found.
first-complete : ∀ {m} (f : Fin m → Bool) {y} → f y ≡ true → Σ (Fin m) (λ z → first f ≡ just z)
first-complete {suc m} f {fz} h = go (f fz) h
  where
  go : ∀ b → b ≡ true → Σ (Fin (suc m)) (λ z → step b (first (λ y → f (fs y))) ≡ just z)
  go true  _ = fz , refl
  go false ()
first-complete {suc m} f {fs y} h with f fz
... | true  = fz , refl
... | false with first-complete (λ y → f (fs y)) h
...   | z , eq = fs z , cong (map fs) eq
