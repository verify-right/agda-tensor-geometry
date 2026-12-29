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
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; _+_; _*_; 0ℚ; 1ℚ; ½; NonNegative; Positive; _≤_)
open import Data.Rational.Properties using (nonNegative⁻¹; pos+nonNeg⇒pos; nonNeg+nonNeg⇒nonNeg; pos⇒nonNeg; ≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; pos*pos⇒pos; pos+pos⇒pos; *-monoˡ-≤-pos)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym)
open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Relation.Nullary.Negation.Core using (¬_)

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
