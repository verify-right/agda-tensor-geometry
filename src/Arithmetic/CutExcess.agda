{-# OPTIONS --safe --without-K #-}
-- Excess inequality for one cut, from the set identities of CutMasks.
--
-- Eto, The Integers We Thought We Knew, Lemma A.8, the numerical step.
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Width additivity w⁺ + w⁻ = w(Z) + w(K), hull invariance δ(Z ∪ C) = δ(Z),
-- flatness δ(K) = w(K) on an inhabited intersection, and submodularity
-- δ(Z⁺) + δ(Z⁻) ≥ δ(Z⁺ ∪ Z⁻) + δ(Z⁺ ∩ Z⁻) give
--   δ(Z) + w(K) ≤ δ(Z⁺) + δ(Z⁻)
-- and, writing each width as excess plus hull, e⁺ + e⁻ ≤ e(Z).
-- Subtraction is not used. The second inequality is cancellation of the
-- two hulls after the sums have been regrouped.
--
-- K inhabited is the witness `Nonempty` of the intersection mask. The
-- algebra does not read the site; the geometric statement is only
-- applied when that site exists.
open import Level using (Level)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; cong₂; sym; trans; subst; module ≡-Reasoning)

module Arithmetic.CutExcess
  {a ℓ : Level} {G : Set a}
  (_+_ : G → G → G) (_≤_ : G → G → Set ℓ)
  (≤-refl : ∀ {x} → x ≤ x)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (+-monoʳ : ∀ {x y z} → y ≤ z → (x + y) ≤ (x + z))
  (+-comm : ∀ x y → (x + y) ≡ (y + x))
  (+-assoc : ∀ x y z → ((x + y) + z) ≡ (x + (y + z)))
  (cancelʳ : ∀ {x y k} → (x + k) ≤ (y + k) → x ≤ y)
  where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Subset using (Subset; Nonempty)
open import Data.Vec.Base using (Vec)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet; cut-union)

private
  shuffle : ∀ w x y z → ((w + x) + (y + z)) ≡ ((w + y) + (x + z))
  shuffle w x y z = begin
    (w + x) + (y + z) ≡⟨ +-assoc w x (y + z) ⟩
    w + (x + (y + z)) ≡⟨ cong (w +_) (sym (+-assoc x y z)) ⟩
    w + ((x + y) + z) ≡⟨ cong (λ p → w + (p + z)) (+-comm x y) ⟩
    w + ((y + x) + z) ≡⟨ cong (w +_) (+-assoc y x z) ⟩
    w + (y + (x + z)) ≡⟨ sym (+-assoc w y (x + z)) ⟩
    (w + y) + (x + z) ∎
    where open ≡-Reasoning

-- e⁺ + e⁻ ≤ e(Z), from width = excess + hull on each of the three sets
-- and from δ(Z) + w(K) ≤ δ⁺ + δ⁻.
excess-bound : ∀ e⁺ δ⁺ e⁻ δ⁻ eZ δZ wK →
  ((e⁺ + δ⁺) + (e⁻ + δ⁻)) ≡ ((eZ + δZ) + wK) →
  (δZ + wK) ≤ (δ⁺ + δ⁻) →
  (e⁺ + e⁻) ≤ eZ
excess-bound e⁺ δ⁺ e⁻ δ⁻ eZ δZ wK eq sub =
  cancelʳ (subst (λ t → t ≤ (eZ + (δ⁺ + δ⁻))) (sym grouped) step)
  where
  grouped : ((e⁺ + e⁻) + (δ⁺ + δ⁻)) ≡ (eZ + (δZ + wK))
  grouped = trans (sym (shuffle e⁺ δ⁺ e⁻ δ⁻))
    (trans eq (begin
      (eZ + δZ) + wK ≡⟨ +-assoc eZ δZ wK ⟩
      eZ + (δZ + wK) ∎))
    where open ≡-Reasoning
  step : (eZ + (δZ + wK)) ≤ (eZ + (δ⁺ + δ⁻))
  step = +-monoʳ sub

-- The three width splittings and width additivity produce the equality
-- consumed by excess-bound. δ(K) = w(K) has already replaced δ(K).
from-widths : ∀ w⁺ w⁻ wZ wK δ⁺ δ⁻ δZ e⁺ e⁻ eZ →
  (w⁺ + w⁻) ≡ (wZ + wK) →
  w⁺ ≡ (e⁺ + δ⁺) → w⁻ ≡ (e⁻ + δ⁻) → wZ ≡ (eZ + δZ) →
  (δZ + wK) ≤ (δ⁺ + δ⁻) →
  (e⁺ + e⁻) ≤ eZ
from-widths w⁺ w⁻ wZ wK δ⁺ δ⁻ δZ e⁺ e⁻ eZ add s⁺ s⁻ sZ sub =
  excess-bound e⁺ δ⁺ e⁻ δ⁻ eZ δZ wK
    (trans (sym (cong₂ _+_ s⁺ s⁻)) (trans add (cong (_+ wK) sZ))) sub

------------------------------------------------------------------------
-- One cut. K = Z⁺ ∩ Z⁻ must be inhabited.

module _ {n : ℕ} (ss : Vec Sign n) (Z C : Subset n)
         (w δ : Subset n → G) where

  open import Data.Fin.Subset using (_∪_)

  Z⁺ = closedSide⁺ ss Z C
  Z⁻ = closedSide⁻ ss Z C
  K  = meet ss Z C

  -- Submodularity on the two closed sides, rewritten by cut-union,
  -- hull invariance and flatness of an inhabited K.
  cut-hull : Nonempty K →
    ((δ (Z⁺ ∪ Z⁻) + δ K) ≤ (δ Z⁺ + δ Z⁻)) →
    δ (Z ∪ C) ≡ δ Z →
    δ K ≡ w K →
    (δ Z + w K) ≤ (δ Z⁺ + δ Z⁻)
  cut-hull _ sub hull flat =
    subst (λ t → t ≤ (δ Z⁺ + δ Z⁻)) (sym reduced) sub
    where
    reduced : (δ Z + w K) ≡ (δ (Z⁺ ∪ Z⁻) + δ K)
    reduced =
      trans (cong₂ _+_ (sym hull) (sym flat))
        (cong (λ s → δ s + δ K) (sym (cut-union ss Z C)))

  -- Width additivity and the three splittings, on this inhabited cut.
  cut-excess : Nonempty K →
    ∀ e⁺ e⁻ eZ →
    (w Z⁺ + w Z⁻) ≡ (w (Z ∪ C) + w K) →
    w Z⁺ ≡ (e⁺ + δ Z⁺) →
    w Z⁻ ≡ (e⁻ + δ Z⁻) →
    w (Z ∪ C) ≡ (eZ + δ Z) →
    ((δ (Z⁺ ∪ Z⁻) + δ K) ≤ (δ Z⁺ + δ Z⁻)) →
    δ (Z ∪ C) ≡ δ Z →
    δ K ≡ w K →
    (e⁺ + e⁻) ≤ eZ
  cut-excess inh e⁺ e⁻ eZ add s⁺ s⁻ sZ sub hull flat =
    from-widths (w Z⁺) (w Z⁻) (w (Z ∪ C)) (w K) (δ Z⁺) (δ Z⁻) (δ Z) e⁺ e⁻ eZ
      add s⁺ s⁻ sZ (cut-hull inh sub hull flat)
