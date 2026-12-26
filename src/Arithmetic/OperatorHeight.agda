{-# OPTIONS --safe --without-K #-}
-- Operator height as a signed subadditive defect.
--
-- For a linear map f between normed spaces the height h(f) = log ‖f‖ is an additive logarithmic quantity. It is
-- negative exactly when f strictly contracts, and it is −∞ for the zero map. Composition satisfies
--     h(g∘f) ≤ h(g) + h(f)                                           (submultiplicativity of the operator norm).
-- This module records the order-theoretic content of that statement, with no reals and no nonnegativity assumption.
--
-- Values. Heights live in `Ext = Maybe ℤ`: `nothing` is −∞ and `just n` is the integer n, which may be negative.
-- The order `_≤ₑ_` has −∞ least, and `_+ₑ_` makes −∞ absorbing.
--
-- Convention for the zero map. A map is *zero* when its height is −∞; no other value is assigned to it. Then:
--   * `zero-left`, `zero-right`: a composite with a zero factor is zero. This follows from subadditivity.
--   * `nonzero-factors`: a nonzero composite has two nonzero factors.
--   * the exact law below holds only on finite heights; with −∞ present the defect is "infinite" and no integer
--     correction exists.
--
-- Signed correction. On finite heights a = h g, b = h f, t = h(g∘f) subadditivity gives t ≤ a + b in ℤ, and
--     t + c ≡ a + b,   c = ∣ a + b − t ∣ ∈ ℕ                         (`correction-law`).
-- The natural number c is unique (`correction-unique`), it vanishes iff h(g∘f) = h g + h f (`correction-zero`),
-- and it can be computed whatever the signs of a, b, t. This is the signed counterpart of the canonical correction
-- of `Arithmetic.DefectSubadditive`, whose defects are ℕ-valued; the ℕ module cannot be applied directly because
-- shifting heights to make them nonnegative does not commute with addition of heights.
--
-- Contraction. A map is a contraction when h ≤ 0 (‖f‖ ≤ 1). `contraction-∘` shows contractions are closed under
-- composition. The comparison with `HN.BudgetedMap` is in `Arithmetic.OperatorHeightBudget`.
--
-- Source: Chen–Yuan, arXiv:2611.28474v2 (operator heights; theorem numbers not verified here). The norm
-- inequality ‖g f‖ ≤ ‖g‖ ‖f‖ is standard, e.g. any text on operator norms.
module Arithmetic.OperatorHeight where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _-_; ∣_∣) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)

------------------------------------------------------------------------
-- Extended integers

Ext : Set
Ext = Maybe ℤ

-- −∞
-∞ : Ext
-∞ = nothing

infix 4 _≤ₑ_
data _≤ₑ_ : Ext → Ext → Set where
  -∞≤ : ∀ {x} → -∞ ≤ₑ x
  fin : ∀ {a b} → a ≤ᶻ b → just a ≤ₑ just b

infixl 6 _+ₑ_
_+ₑ_ : Ext → Ext → Ext
just a +ₑ just b = just (a + b)
nothing +ₑ _ = nothing
just _ +ₑ nothing = nothing

≤ₑ-refl : ∀ {x} → x ≤ₑ x
≤ₑ-refl {just a} = fin ZP.≤-refl
≤ₑ-refl {nothing} = -∞≤

≤ₑ-trans : ∀ {x y z} → x ≤ₑ y → y ≤ₑ z → x ≤ₑ z
≤ₑ-trans -∞≤ _ = -∞≤
≤ₑ-trans (fin p) (fin q) = fin (ZP.≤-trans p q)

absorbʳ : ∀ x → x +ₑ -∞ ≡ -∞
absorbʳ (just _) = refl
absorbʳ nothing = refl

-- Nothing lies strictly below −∞.
≤-∞⇒-∞ : ∀ {x} → x ≤ₑ -∞ → x ≡ -∞
≤-∞⇒-∞ -∞≤ = refl

------------------------------------------------------------------------
-- Heights on a composition

private
  nothing≢just : ∀ {x : ℤ} {B : Set} → nothing ≡ just x → B
  nothing≢just ()

module _ {A : Set} (_∘_ : A → A → A) (h : A → Ext) where

  Subadditive : Set
  Subadditive = ∀ g f → h (g ∘ f) ≤ₑ h g +ₑ h f

  Zero : A → Set
  Zero f = h f ≡ -∞

  module _ (sub : Subadditive) where

    -- A zero factor makes the composite zero.
    zero-left : ∀ {g} (f : A) → Zero g → Zero (g ∘ f)
    zero-left {g} f z = ≤-∞⇒-∞ (PE.subst (λ x → h (g ∘ f) ≤ₑ x +ₑ h f) z (sub g f))

    zero-right : ∀ g {f} → Zero f → Zero (g ∘ f)
    zero-right g {f} z = ≤-∞⇒-∞ (PE.subst (h (g ∘ f) ≤ₑ_) (absorbʳ (h g))
      (PE.subst (λ x → h (g ∘ f) ≤ₑ h g +ₑ x) z (sub g f)))

    -- Contrapositive: a finite composite has finite factors.
    finite-factors : ∀ g f {t} → h (g ∘ f) ≡ just t → ∃ λ a → ∃ λ b → h g ≡ just a × h f ≡ just b
    finite-factors g f {t} e = go (h g) (h f) refl refl (sub g f)
      where
      go : ∀ x y → h g ≡ x → h f ≡ y → h (g ∘ f) ≤ₑ x +ₑ y → ∃ λ a → ∃ λ b → h g ≡ just a × h f ≡ just b
      go (just a) (just b) pg pf _ = a , b , pg , pf
      go nothing y pg pf s = ⊥-elim (nothing≢just (PE.trans (PE.sym (≤-∞⇒-∞ s)) e))
      go (just a) nothing pg pf s = ⊥-elim (nothing≢just (PE.trans (PE.sym (≤-∞⇒-∞ s)) e))

------------------------------------------------------------------------
-- The signed correction on finite heights

-- t ≤ a + b has the exact form  t + c ≡ a + b  with c = ∣ t − (a + b) ∣.
correction : ℤ → ℤ → ℤ → ℕ
correction t a b = ∣ t - (a + b) ∣

-- t + (s − t) ≡ s.
add-diff : ∀ t s → t + (s - t) ≡ s
add-diff t s = PE.trans (ZP.+-comm t (s - t))
  (PE.trans (ZP.+-assoc s (ℤ.- t) t)
    (PE.trans (PE.cong (λ z → s + z) (ZP.+-inverseˡ t)) (ZP.+-identityʳ s)))

correction-law : ∀ {t a b} → t ≤ᶻ a + b → t + + correction t a b ≡ a + b
correction-law {t} {a} {b} le = PE.trans (PE.cong (λ z → t + z) (ZP.∣-∣-≤ le)) (add-diff t (a + b))

-- The correction is the only natural number with this property.
cancelˡ : ∀ t x y → t + x ≡ t + y → x ≡ y
cancelˡ t x y e = PE.trans (PE.sym (inv x)) (PE.trans (PE.cong (λ z → ℤ.- t + z) e) (inv y))
  where
  inv : ∀ z → (ℤ.- t) + (t + z) ≡ z
  inv z = PE.trans (PE.sym (ZP.+-assoc (ℤ.- t) t z)) (PE.trans (PE.cong (λ w → w + z) (ZP.+-inverseˡ t)) (ZP.+-identityˡ z))

correction-unique : ∀ {t s} {c c′ : ℕ} → t + + c ≡ s → t + + c′ ≡ s → c ≡ c′
correction-unique {t} {c = c} {c′} e e′ = ZP.+-injective (cancelˡ t _ _ (PE.trans e (PE.sym e′)))

-- The correction vanishes iff the law is additive.
correction-zero : ∀ {t a b} → t ≤ᶻ a + b → correction t a b ≡ 0 → t ≡ a + b
correction-zero {t} {a} {b} le z =
  PE.trans (PE.sym (ZP.+-identityʳ t)) (PE.trans (PE.cong (λ c → t + + c) (PE.sym z)) (correction-law {t} {a} {b} le))

additive-zero : ∀ {t a b} → t ≡ a + b → correction t a b ≡ 0
additive-zero {t} {a} {b} e = correction-unique {t} {a + b} {correction t a b} {0}
  (correction-law {t} {a} {b} (ZP.≤-reflexive e)) (PE.trans (ZP.+-identityʳ t) e)

-- Pairwise form: the correction of a composable pair of finite height.
pair-law : ∀ {t a b} → just t ≤ₑ just (a + b) → t + + correction t a b ≡ a + b
pair-law {t} {a} {b} (fin le) = correction-law {t} {a} {b} le

------------------------------------------------------------------------
-- Contractions

module _ {A : Set} (_∘_ : A → A → A) (h : A → Ext) where

  -- ‖f‖ ≤ 1.
  Contraction : A → Set
  Contraction f = h f ≤ₑ just 0ℤ

  +ₑ-mono : ∀ {x y u v} → x ≤ₑ u → y ≤ₑ v → x +ₑ y ≤ₑ u +ₑ v
  +ₑ-mono -∞≤ _ = -∞≤
  +ₑ-mono (fin p) -∞≤ = -∞≤
  +ₑ-mono (fin p) (fin q) = fin (ZP.+-mono-≤ p q)

  contraction-∘ : Subadditive _∘_ h → ∀ {g f} → Contraction g → Contraction f → Contraction (g ∘ f)
  contraction-∘ sub {g} {f} cg cf = ≤ₑ-trans (sub g f) (≤ₑ-trans (+ₑ-mono cg cf) (fin (ZP.≤-reflexive refl)))
