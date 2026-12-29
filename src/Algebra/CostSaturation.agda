{-# OPTIONS --safe --without-K #-}
-- Rational cost relations on a commutative monoid and their double-negation saturation.
--
-- C x r reads "r is an available upper cost for x".  The laws are upward closure,
-- C 0 0, addition of costs, and the root rule C (xⁿ) (n r) ⇒ C x r.
-- The saturation H x r = ∀ δ>0. ¬¬ C x (r+δ) satisfies the same laws and is stable under
-- vanishing slack.  Only negation introduction and the monad structure of ¬¬ are used.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
module Algebra.CostSaturation where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; _+_; _*_; 0ℚ; 1ℚ; ½; NonNegative; Positive; _≤_)
open import Data.Rational.Properties using (nonNegative⁻¹; pos+nonNeg⇒pos; nonNeg+nonNeg⇒nonNeg; pos⇒nonNeg; ≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; pos*pos⇒pos; pos+pos⇒pos; *-monoˡ-≤-pos; *-monoˡ-≤-nonNeg; _≤?_; ≰⇒>; <⇒≤)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym)
open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Empty using (⊥-elim)

-- Double negation as a monad.
¬¬_ : ∀ {a} → Set a → Set a
¬¬ A = ¬ ¬ A

¬¬-return : ∀ {a} {A : Set a} → A → ¬¬ A
¬¬-return x k = k x

¬¬-map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → ¬¬ A → ¬¬ B
¬¬-map f m k = m (λ x → k (f x))

¬¬-bind : ∀ {a b} {A : Set a} {B : Set b} → ¬¬ A → (A → ¬¬ B) → ¬¬ B
¬¬-bind m f k = m (λ x → f x k)

¬¬-pair : ∀ {a b} {A : Set a} {B : Set b} → ¬¬ A → ¬¬ B → ¬¬ (A × B)
¬¬-pair m n = ¬¬-bind m (λ x → ¬¬-map (x ,_) n)

module _ {c ℓ} (M : CommutativeMonoid c ℓ) where
  open CommutativeMonoid M

  -- n-fold power xⁿ⁺¹.
  rep : ℕ → Carrier → Carrier
  rep zero x = x
  rep (suc k) x = x ∙ rep k x

  natQ : ℕ → ℚ
  natQ zero = 0ℚ
  natQ (suc n) = 1ℚ + natQ n

  record CostRelation (p : Level) : Set (c ⊔ ℓ ⊔ lsuc p) where
    field
      C : Carrier → ℚ → Set p
      cong : ∀ {x y r} → x ≈ y → C x r → C y r
      up : ∀ {x r s} → C x r → r ≤ s → C x s
      unit : C ε 0ℚ
      add : ∀ {x y r s} → C x r → C y s → C (x ∙ y) (r + s)
      root : ∀ {x r} k → C (rep k x) (natQ (suc k) * r) → C x r

  module Saturation {p} (R : CostRelation p) where
    open CostRelation R

    -- Saturation.
    H : Carrier → ℚ → Set p
    H x r = ∀ δ .{{_ : Positive δ}} → ¬¬ C x (r + δ)

    private
      half : ∀ δ .{{_ : Positive δ}} → Positive (½ * δ)
      half δ = pos*pos⇒pos ½ δ

      natQ-nn : ∀ n → NonNegative (natQ n)
      natQ-nn zero = _
      natQ-nn (suc n) = nonNeg+nonNeg⇒nonNeg 1ℚ {{_}} (natQ n) {{natQ-nn n}}

      natQ-pos : ∀ k → Positive (natQ (suc k))
      natQ-pos k = pos+nonNeg⇒pos 1ℚ (natQ k) {{natQ-nn k}}

      split : ∀ r δ → (r + ½ * δ) + ½ * δ ≡ r + δ
      split = solve-∀

      join : ∀ r s δ → (r + ½ * δ) + (s + ½ * δ) ≡ (r + s) + δ
      join = solve-∀

      scale : ∀ n r δ → n * r + n * δ ≡ n * (r + δ)
      scale = solve-∀

      shift : ∀ r → r ≡ r + 0ℚ
      shift = solve-∀

      slack-≤ : ∀ r δ .{{_ : Positive δ}} → r ≤ r + δ
      slack-≤ r δ = ≤-trans (≤-reflexive (shift r)) (+-mono-≤ (≤-refl {r}) (nonNegative⁻¹ δ {{pos⇒nonNeg δ}}))

    C⇒H : ∀ {x r} → C x r → H x r
    C⇒H cx δ = ¬¬-return (up cx (slack-≤ _ δ))

    H-cong : ∀ {x y r} → x ≈ y → H x r → H y r
    H-cong x≈y hx δ = ¬¬-map (cong x≈y) (hx δ)

    H-up : ∀ {x r s} → H x r → r ≤ s → H x s
    H-up hx r≤s δ = ¬¬-map (λ c → up c (+-mono-≤ r≤s (≤-refl {δ}))) (hx δ)

    H-unit : H ε 0ℚ
    H-unit = C⇒H unit

    H-add : ∀ {x y r s} → H x r → H y s → H (x ∙ y) (r + s)
    H-add {x} {y} {r} {s} hx hy δ =
      ¬¬-map (λ { (a , b) → up (add a b) (≤-reflexive (join r s δ)) })
                      (¬¬-pair (hx (½ * δ) {{half δ}}) (hy (½ * δ) {{half δ}}))

    H-root : ∀ {x r} k → H (rep k x) (natQ (suc k) * r) → H x r
    H-root {r = r} k h δ =
      ¬¬-map (λ c → root k (up c (≤-reflexive (scale (natQ (suc k)) r δ))))
        (h (natQ (suc k) * δ) {{pos*pos⇒pos (natQ (suc k)) {{natQ-pos k}} δ}})

    -- Closure under vanishing slack.
    H-stable : ∀ {x r} → (∀ ε .{{_ : Positive ε}} → H x (r + ε)) → H x r
    H-stable {r = r} h δ =
      ¬¬-map (λ (c : C _ ((r + ½ * δ) + ½ * δ)) → up c (≤-reflexive (split r δ))) (h (½ * δ) {{half δ}} (½ * δ) {{half δ}})

    saturation : CostRelation p
    saturation = record
      { C = H
      ; cong = λ {x} {y} {r} → H-cong {x} {y} {r}
      ; up = λ {x} {r} {s} → H-up {x} {r} {s}
      ; unit = H-unit
      ; add = λ {x} {y} {r} {s} → H-add {x} {y} {r} {s}
      ; root = λ {x} {r} → H-root {x} {r}
      }

    -- Lower bounds and pinning (R12-GLN-CAMPAIGN §3).
    -- s is a lower bound for a if H a u implies s ≤ u.  a is pinned if every lower bound s
    -- of a allows cancellation H (x ∙ a) r ⇒ H x (r - s), stated without subtraction.
    LowerBound : Carrier → ℚ → Set p
    LowerBound a s = ∀ u → H a u → s ≤ u

    Pinned : Carrier → Set (c ⊔ p)
    Pinned a = ∀ s → LowerBound a s → ∀ {x r t} → r ≤ t + s → H (x ∙ a) r → H x t

    -- The unit is pinned: H ε 0 forces every lower bound s to satisfy s ≤ 0.
    unit-pinned : Pinned ε
    unit-pinned s lb {x} {r} {t} r≤t+s hx = H-up {x} {r} {t} (H-cong {x ∙ ε} {x} {r} (identityʳ x) hx) (≤-trans {r} {t + s} {t} r≤t+s (t+s≤t {t}))
      where
        s≤0 : s ≤ 0ℚ
        s≤0 = lb 0ℚ H-unit
        t+s≤t : ∀ {t} → t + s ≤ t
        t+s≤t {t} = ≤-trans (+-mono-≤ (≤-refl {t}) s≤0) (≤-reflexive (≡-sym (shift t)))

    -- Bisection (R12-GLN-CAMPAIGN §3, first step of P-saturation).
    -- From a lower bound s and an available cost u with u ≤ s + w, ¬¬-many halvings give a
    -- lower bound s' ≥ s and an available cost u' with u' ≤ s' + shrinkⁿ n w.
    -- The case split H a m ⊎ ¬ H a m is ¬¬-valid; ¬ H a m makes m a lower bound by upward closure.
    private
      quarter : ∀ w .{{_ : Positive w}} → Positive (½ * (½ * w))
      quarter w = half (½ * w) {{half w}}

      id0 : ∀ u → u ≡ ½ * u + ½ * u
      id0 = solve-∀

      id1 : ∀ s w → (½ * s + ½ * (s + w)) + ½ * (½ * w) ≡ s + (½ * w + ½ * (½ * w))
      id1 = solve-∀

      id2 : ∀ s u w → ½ * u + ½ * (s + w) ≡ (½ * s + ½ * u) + ½ * w
      id2 = solve-∀

      half-mono : ∀ {a b} → a ≤ b → ½ * a ≤ ½ * b
      half-mono {a} {b} a≤b = *-monoˡ-≤-nonNeg ½ a≤b

    shrink : ℚ → ℚ
    shrink w = ½ * w + ½ * (½ * w)

    shrinkⁿ : ℕ → ℚ → ℚ
    shrinkⁿ zero w = w
    shrinkⁿ (suc n) w = shrinkⁿ n (shrink w)

    shrink-pos : ∀ w .{{_ : Positive w}} → Positive (shrink w)
    shrink-pos w = pos+pos⇒pos (½ * w) {{half w}} (½ * (½ * w)) {{quarter w}}

    -- Bracket a s0 w: a lower bound above s0 and an available cost within w of it.
    Bracket : Carrier → ℚ → ℚ → Set p
    Bracket a s0 w = Σ ℚ (λ s → Σ ℚ (λ u → s0 ≤ s × LowerBound a s × C a u × u ≤ s + w))

    lem : ∀ {A : Set p} → ¬¬ (A ⊎ ¬ A)
    lem k = k (inj₂ (λ x → k (inj₁ x)))

    private
      -- Case m is H-available: replace u by m + w/4.
      stepH : ∀ {a s u} w .{{_ : Positive w}} → LowerBound a s → u ≤ s + w → H a (½ * s + ½ * u)
              → ¬¬ Bracket a s (shrink w)
      stepH {a} {s} {u} w lb u≤ ha =
        ¬¬-map (λ (c : C a ((½ * s + ½ * u) + ½ * (½ * w))) →
                  s , _ , ≤-refl {s} , lb , c ,
                  ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {½ * s}) (half-mono u≤)) (≤-refl {½ * (½ * w)})) (≤-reflexive (id1 s w)))
               (ha (½ * (½ * w)) {{quarter w}})

      -- Case m is not H-available: m is a lower bound.
      stepL : ∀ {a s u} w .{{_ : Positive w}} → LowerBound a s → C a u → u ≤ s + w → ¬ H a (½ * s + ½ * u)
              → Bracket a s (shrink w)
      stepL {a} {s} {u} w lb cu u≤ nh = m , u , s≤m , lbm , cu , u≤m+
        where
          m : ℚ
          m = ½ * s + ½ * u
          s≤u : s ≤ u
          s≤u = lb u (C⇒H {a} cu)
          s≤m : s ≤ m
          s≤m = ≤-trans (≤-reflexive (id0 s)) (+-mono-≤ (≤-refl {½ * s}) (half-mono s≤u))
          aux : ∀ v → H a v → Dec (m ≤ v) → m ≤ v
          aux v hv (yes q) = q
          aux v hv (no ¬q) = ⊥-elim (nh (H-up {a} {v} {m} hv (<⇒≤ (≰⇒> ¬q))))
          lbm : LowerBound a m
          lbm v hv = aux v hv (m ≤? v)
          u≤m+ : u ≤ m + shrink w
          u≤m+ = ≤-trans (≤-reflexive (id0 u))
                   (≤-trans (+-mono-≤ (≤-refl {½ * u}) (half-mono u≤))
                     (≤-trans (≤-reflexive (id2 s u w)) (+-mono-≤ (≤-refl {m}) (slack-≤ (½ * w) (½ * (½ * w)) {{quarter w}}))))

    bisect-step : ∀ {a s u} w .{{_ : Positive w}} → LowerBound a s → C a u → u ≤ s + w
                  → ¬¬ Bracket a s (shrink w)
    bisect-step {a} {s} {u} w lb cu u≤ =
      ¬¬-bind (lem {H a (½ * s + ½ * u)})
        (λ { (inj₁ h) → stepH w lb u≤ h
           ; (inj₂ nh) → ¬¬-return (stepL w lb cu u≤ nh) })

    bisect : ∀ {a s0 u0 w} .{{_ : Positive w}} n → LowerBound a s0 → C a u0 → u0 ≤ s0 + w
             → ¬¬ Bracket a s0 (shrinkⁿ n w)
    bisect zero lb cu u≤ = ¬¬-return (_ , _ , ≤-refl , lb , cu , u≤)
    bisect {a} {s0} {u0} {w} (suc n) lb cu u≤ =
      ¬¬-bind (bisect-step {a} {s0} {u0} w lb cu u≤) next
      where
        next : Bracket a s0 (shrink w) → ¬¬ Bracket a s0 (shrinkⁿ n (shrink w))
        next (s1 , u1 , s0≤s1 , lb1 , c1 , u1≤) =
          ¬¬-map (λ { (s2 , u2 , s1≤s2 , r) → s2 , u2 , ≤-trans s0≤s1 s1≤s2 , r })
                 (bisect {a} {s1} {u1} {shrink w} {{shrink-pos w}} n lb1 c1 u1≤)
