{-# OPTIONS --safe --without-K #-}
-- Persistence under P-saturation (R12-GLN-CAMPAIGN §3, "Every lower bound t for a persists").
--
-- Fix a lower bound s0 and an available cost u0 of a, and let Hp be the P-saturation of H
-- (Algebra.CostPSaturation.PSat).  With the unit bounded below by 0:
--   `lb-old`   a pinned class y with H-lower bound t keeps t as lower bound for Hp.
--              A P-witness H (y ∙ aⁿ) (r + n s) at r < t cancels y to H aⁿ (r + n s - t);
--              the root of aⁿ (n > 0) or the unit bound (n = 0) gives n s ≤ r + n s - t.
--   `valid-P`  a rule valid in H is valid in Hp (`rule-sync`: one catalyst count and one
--              lower bound for all premises).
-- Only negation introduction, the ¬¬ monad and decidable ≤ on ℚ are used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostPinPersist {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Rational.Base using (ℚ; _+_; _*_; -_; ½; Positive; positive; _≤_; _<_; 0ℚ)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; ≰⇒>; _≤?_; positive⁻¹; pos*pos⇒pos; <-irrefl; ≤-<-trans; <-≤-trans; +-mono-<-≤; +-monoʳ-<; +-inverseʳ; +-identityʳ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (sym to ≡-sym; refl to ≡-refl; trans to ≡-trans)
open import Relation.Nullary.Decidable.Core using (yes; no)

open CommutativeMonoid M using (Carrier; _∙_; ε; _≈_; comm; sym; assoc; identityʳ; identityˡ)
open Saturation M R
open CostRelation R using (C)
open import Algebra.CostSatLift M R using (Valid; ValidH)
open import Algebra.CostFiniteTable M R using (¬¬-all)
open import Algebra.CostPSaturation M R
open Wit

module _ {a : Carrier} {s0 u0 : ℚ} (lb0 : LowerBound a s0) (cu0 : C a u0) where
  open PSat lb0 cu0

  private
    nq : ℕ → ℚ
    nq = natQ M

    -- aⁿ costs at least n σ when σ bounds a and the unit is bounded below by 0.
    npow-lb : ∀ {σ v} → LowerBound ε 0ℚ → ∀ n → LowerBound a σ → H (npow n a) v → nq n * σ ≤ v
    npow-lb {σ} ulb ℕ.zero lbσ hv = ≤-trans (≤-reflexive (z σ)) (ulb _ hv)
      where z : ∀ σ → 0ℚ * σ ≡ 0ℚ
            z = solve-∀
    npow-lb ulb (ℕ.suc m) lbσ hv = root-lb {a} {m} lbσ hv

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

    -- K σ ≤ (r + K σ) - t  gives  t ≤ r.
    tail : ∀ r K σ t → K * σ ≤ (r + K * σ) + - t → t ≤ r
    tail r K σ t le = ≤-trans (≤-reflexive (≡-sym (e1 t))) (≤-trans (+-mono-≤ (≤-refl {t}) le') (≤-reflexive (e2 r K σ t)))
      where
        e1 : ∀ t → t + 0ℚ ≡ t
        e1 = solve-∀
        le' : 0ℚ ≤ ((r + K * σ) + - t) + - (K * σ)
        le' = ≤-trans (≤-reflexive (≡-sym (+-inverseʳ (K * σ)))) (+-mono-≤ le (≤-refl { - (K * σ) }))
        e2 : ∀ r K σ t → t + (((r + K * σ) + - t) + - (K * σ)) ≡ r
        e2 = solve-∀

  -- Old pinned lower bounds persist.
  lb-old : LowerBound ε 0ℚ → ∀ {y t} → Pinned y → LowerBound y t → LowerBound' y t
  lb-old ulb {y} {t} py lbt u hu with t ≤? u
  ... | yes q = q
  ... | no ¬q = ⊥-elim (hu δ {{positive 0<δ}} absurd)
    where
      u<t : u < t
      u<t = ≰⇒> ¬q
      δ : ℚ
      δ = ½ * (t + - u)
      0<δ : 0ℚ < δ
      0<δ = half-gap u t u<t
      absurd : Wit a y (u + δ) → ⊥
      absurd W = <-irrefl ≡-refl (≤-<-trans (≤-trans t≤ (≤-refl {u + δ})) (lt-step u t u<t))
        where
          K : ℚ
          K = nq (n W)
          r : ℚ
          r = (u + δ) + K * s W
          -- cancel y: H (aⁿ ∙ y) r ⇒ H aⁿ (r - t)
          h1 : H (npow (n W) a ∙ y) r
          h1 = H-cong {y ∙ npow (n W) a} {npow (n W) a ∙ y} {r} (comm y (npow (n W) a)) (h W)
          h2 : H (npow (n W) a) (r + - t)
          h2 = py t lbt {npow (n W) a} {r} {r + - t} (≤-reflexive (e r t)) h1
            where e : ∀ r t → r ≡ (r + - t) + t
                  e = solve-∀
          t≤ : t ≤ u + δ
          t≤ = tail (u + δ) K (s W) t (npow-lb ulb (n W) (lb W) h2)

  -- A rule valid in H is valid in Hp.
  valid-P : ∀ {k x r} {ys : Fin k → Carrier} {ss : Fin k → ℚ} → ValidH x r ys ss
          → ∀ w t → (∀ i → Hp (ys i ∙ w) (ss i + t)) → Hp (x ∙ w) (r + t)
  valid-P {k} {x} {r} {ys} {ss} v w t prem δ =
    ¬¬-bind (¬¬-all (λ i → prem i (½ * δ) {{hp}})) go
    where
      hp : Positive (½ * δ)
      hp = pos*pos⇒pos ½ δ
      ρ : Rule k
      ρ = record { tgt = x ; cost = r ; ys = ys ; prices = ss ; valid = v }
      e1 : ∀ s t δ → (s + t) + δ ≡ s + (t + δ)
      e1 = solve-∀
      e3 : ∀ δ → ½ * δ + ½ * δ ≡ δ
      e3 = solve-∀
      go : (∀ i → Wit a (ys i ∙ w) ((ss i + t) + ½ * δ)) → ¬¬ Wit a (x ∙ w) ((r + t) + δ)
      go W = ¬¬-map (λ V → wit-up V (≤-reflexive (≡-trans (e2' r t δ) (cong ((r + t) +_) (e3 δ)))))
                    (rule-sync ρ lb0 cu0 w (t + ½ * δ)
                       (λ i → wit-up (W i) (≤-reflexive (e1 (ss i) t (½ * δ)))) (½ * δ) (positive⁻¹ (½ * δ) {{hp}}))
        where e2' : ∀ r t δ → (r + (t + ½ * δ)) + ½ * δ ≡ (r + t) + (½ * δ + ½ * δ)
              e2' = solve-∀
