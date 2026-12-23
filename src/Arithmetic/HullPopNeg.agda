{-# OPTIONS --safe --without-K #-}
-- The pop lemmas of Arithmetic.HullPop for the decreasing order a >ˡ b.
--
-- The point reflection x ↦ −x reverses the order <ˡ and preserves `orient`
-- (it is a rotation by π), so the lemmas for <ˡ transfer to >ˡ.
module Arithmetic.HullPopNeg where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullPop
open import Arithmetic.LexOrder
open import Arithmetic.Orientation using (orient)
open import Arithmetic.ProjectionChain using (neg)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)

infix 4 _>ˡ_

_>ˡ_ : Point → Point → Set
a >ˡ b = b <ˡ a

>ˡ-trans : ∀ {a b c} → a >ˡ b → b >ˡ c → a >ˡ c
>ˡ-trans h k = <ˡ-trans k h

<ˡ-neg : ∀ {a b} → a <ˡ b → neg b <ˡ neg a
<ˡ-neg {a₁ , a₂} {b₁ , b₂} (inj₁ h) = inj₁ (Q.neg-antimono-< h)
<ˡ-neg {a₁ , a₂} {b₁ , b₂} (inj₂ (refl , h)) = inj₂ (refl , Q.neg-antimono-< h)

orient-neg : ∀ p q r → orient (neg p) (neg q) (neg r) ≡ orient p q r
orient-neg (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = lem p₁ p₂ q₁ q₂ r₁ r₂
  where
  lem : ∀ p₁ p₂ q₁ q₂ r₁ r₂ →
    ((- q₁) - (- p₁)) * ((- r₂) - (- p₂)) - ((- q₂) - (- p₂)) * ((- r₁) - (- p₁))
    ≡ (q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁)
  lem = solve-∀


pop₁ᵒ : ∀ {p b a z} → p >ˡ b → b >ˡ a → (b >ˡ z ⊎ b ≡ z) → (z >ˡ a ⊎ z ≡ a) →
  0ℚ ≤ orient b a z → orient p b a ≤ 0ℚ → 0ℚ ≤ orient p a z
pop₁ᵒ {p} {b} {a} {z} pb ba bz za g pba =
  subst (0ℚ ≤_) (orient-neg p a z)
    (pop₁ {neg p} {neg b} {neg a} {neg z} (<ˡ-neg pb) (<ˡ-neg ba) (⪯-neg′ bz) (⪯-neg″ za)
      (subst (0ℚ ≤_) (sym (orient-neg b a z)) g) (subst (_≤ 0ℚ) (sym (orient-neg p b a)) pba))
  where
  ⪯-neg′ : (z <ˡ b ⊎ b ≡ z) → neg b <ˡ neg z ⊎ neg b ≡ neg z
  ⪯-neg′ (inj₁ h) = inj₁ (<ˡ-neg h)
  ⪯-neg′ (inj₂ refl) = inj₂ refl
  ⪯-neg″ : (a <ˡ z ⊎ z ≡ a) → neg z <ˡ neg a ⊎ neg z ≡ neg a
  ⪯-neg″ (inj₁ h) = inj₁ (<ˡ-neg h)
  ⪯-neg″ (inj₂ refl) = inj₂ refl

pop₂ᵒ : ∀ {p a c z} → p >ˡ a → a >ˡ c → (p >ˡ z ⊎ p ≡ z) → (z >ˡ a ⊎ z ≡ a) →
  0ℚ ≤ orient p a z → orient p a c ≤ 0ℚ → 0ℚ ≤ orient p c z
pop₂ᵒ {p} {a} {c} {z} pa ac pz za f pac =
  subst (0ℚ ≤_) (orient-neg p c z)
    (pop₂ {neg p} {neg a} {neg c} {neg z} (<ˡ-neg pa) (<ˡ-neg ac) (⪯-neg′ pz) (⪯-neg″ za)
      (subst (0ℚ ≤_) (sym (orient-neg p a z)) f) (subst (_≤ 0ℚ) (sym (orient-neg p a c)) pac))
  where
  ⪯-neg′ : (z <ˡ p ⊎ p ≡ z) → neg p <ˡ neg z ⊎ neg p ≡ neg z
  ⪯-neg′ (inj₁ h) = inj₁ (<ˡ-neg h)
  ⪯-neg′ (inj₂ refl) = inj₂ refl
  ⪯-neg″ : (a <ˡ z ⊎ z ≡ a) → neg z <ˡ neg a ⊎ neg z ≡ neg a
  ⪯-neg″ (inj₁ h) = inj₁ (<ˡ-neg h)
  ⪯-neg″ (inj₂ refl) = inj₂ refl
