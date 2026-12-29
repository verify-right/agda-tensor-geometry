{-# OPTIONS --safe --without-K #-}
-- Lifting lower bounds, pins and rules from a cost relation to its saturation.
--
-- For a cost relation R with saturation H (Algebra.CostSaturation):
--   `lb-lift`     a lower bound for C is a lower bound for H,
--   `pinned-lift` cancellation of a lower-bounded class for C gives cancellation for H,
--   `valid-sat`   a rule valid for all catalysts in C is valid in H (one common slack for the
--                 finitely many premises).
-- Only negation introduction, the ¬¬ monad and decidable ≤ on ℚ are used.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostSatLift {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; _+_; _*_; -_; ½; Positive; positive; _≤_; _<_; 0ℚ)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; ≰⇒>; _≤?_; positive⁻¹; pos*pos⇒pos; <-irrefl; ≤-<-trans; <-≤-trans; +-mono-<-≤; +-monoʳ-<; +-inverseʳ; +-identityʳ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym; refl to ≡-refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open CommutativeMonoid M using (Carrier; _∙_; ε)
open Saturation M R
open CostRelation R using (C; up)
open import Algebra.CostFiniteTable M R using (¬¬-all)

private
  half-gap : ∀ u s → u < s → 0ℚ < ½ * (s + - u)
  half-gap u s u<s = positive⁻¹ (½ * (s + - u)) {{pos*pos⇒pos ½ (s + - u) {{positive 0<d}}}}
    where 0<d : 0ℚ < s + - u
          0<d = ≤-<-trans (≤-reflexive (≡-sym (+-inverseʳ u))) (+-mono-<-≤ u<s (≤-refl { - u }))

  dbl : ∀ u s → (u + ½ * (s + - u)) + ½ * (s + - u) ≡ s
  dbl = solve-∀

  lt-step : ∀ u s → u < s → (u + ½ * (s + - u)) < s
  lt-step u s u<s =
    ≤-<-trans (≤-reflexive (≡-sym (+-identityʳ x))) (<-≤-trans (+-monoʳ-< x (half-gap u s u<s)) (≤-reflexive (dbl u s)))
    where x = u + ½ * (s + - u)

-- A lower bound for C is a lower bound for H.
lb-lift : ∀ {z s} → (∀ u → C z u → s ≤ u) → LowerBound z s
lb-lift {z} {s} lb u hu with s ≤? u
... | yes q = q
... | no ¬q = ⊥-elim (hu δ {{positive 0<δ}} (λ cz → <-irrefl ≡-refl (≤-<-trans (lb _ cz) (lt-step u s u<s))))
  where
    u<s : u < s
    u<s = ≰⇒> ¬q
    δ : ℚ
    δ = ½ * (s + - u)
    0<δ : 0ℚ < δ
    0<δ = half-gap u s u<s

-- Cancellation of z for C gives cancellation for H.
pinned-lift : ∀ {z} → (∀ s → (∀ u → C z u → s ≤ u) → ∀ {x r t} → r ≤ t + s → C (x ∙ z) r → C x t)
            → Pinned z
pinned-lift {z} pin σ lbH {x} {r} {t} le hxz δ =
  ¬¬-map (pin σ (λ u cu → lbH u (C⇒H cu)) {x} {r + δ} {t + δ} (≤-trans (+-mono-≤ le (≤-refl {δ})) (≤-reflexive (re t σ δ)))) (hxz δ)
  where
    re : ∀ t σ δ → (t + σ) + δ ≡ (t + δ) + σ
    re = solve-∀

-- A finite rule x ≤ (yᵢ , sᵢ) valid for every catalyst w and offset t.
Valid : ∀ {k} → Carrier → ℚ → (Fin k → Carrier) → (Fin k → ℚ) → Set (c ⊔ˡ p)
Valid {k} x r ys ss = ∀ w t → (∀ i → C (ys i ∙ w) (ss i + t)) → C (x ∙ w) (r + t)

ValidH : ∀ {k} → Carrier → ℚ → (Fin k → Carrier) → (Fin k → ℚ) → Set (c ⊔ˡ p)
ValidH {k} x r ys ss = ∀ w t → (∀ i → H (ys i ∙ w) (ss i + t)) → H (x ∙ w) (r + t)

valid-sat : ∀ {k x r} {ys : Fin k → Carrier} {ss : Fin k → ℚ} → Valid x r ys ss → ValidH x r ys ss
valid-sat {k} {x} {r} {ys} {ss} v w t prem δ =
  ¬¬-map (λ cs → up (v w (t + δ) (λ i → up (cs i) (≤-reflexive (e1 (ss i) t δ)))) (≤-reflexive (e2 r t δ)))
         (¬¬-all (λ i → prem i δ))
  where
    e1 : ∀ s t δ → (s + t) + δ ≡ s + (t + δ)
    e1 = solve-∀
    e2 : ∀ r t δ → r + (t + δ) ≡ (r + t) + δ
    e2 = solve-∀
