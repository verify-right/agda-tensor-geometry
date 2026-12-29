{-# OPTIONS --safe --without-K #-}
-- Positive part of a rational.
--
-- pos q is q when 0 ≤ q, and 0 otherwise. For all rationals x and y
-- the square of pos (x + y) is at most
--
--   pos x * pos x + (pos x + pos x) * y + y * y,
--
-- and that expression equals (pos x + y) * (pos x + y). If 0 ≤ x,
-- compare pos (x + y) with x + y. If x < 0, the right-hand side is
-- y * y: x + y is negative, or it lies between 0 and y. Each split is
-- the decidable test 0 ≤? _. A contradictory answer is removed by
-- negation elimination.

module Arithmetic.PositivePartSquare where

open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; nonNegative; nonPositive)
open import Data.Rational.Properties
  using (_≤?_; ≤-reflexive; ≤-trans; <⇒≤; ≰⇒>; +-monoˡ-≤; +-assoc; +-identityˡ
        ; *-comm; *-distribˡ-+; *-distribʳ-+; *-zeroˡ
        ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg
        ; nonNegative⁻¹; nonNeg*nonNeg⇒nonNeg; nonPos*nonPos⇒nonNeg)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

-- The positive part, by the decidable comparison with zero.
pos : ℚ → ℚ
pos q with 0ℚ ≤? q
... | yes _ = q
... | no  _ = 0ℚ

pos-yes : ∀ {q} → 0ℚ ≤ q → pos q ≡ q
pos-yes {q} 0≤q with 0ℚ ≤? q
... | yes _    = refl
... | no  ¬0≤q = ⊥-elim (¬0≤q 0≤q)

pos-no : ∀ {q} → ¬ (0ℚ ≤ q) → pos q ≡ 0ℚ
pos-no {q} ¬0≤q with 0ℚ ≤? q
... | yes 0≤q = ⊥-elim (¬0≤q 0≤q)
... | no  _   = refl

-- A square is nonnegative. The negative case is a product of nonpositive factors.
sq-nonneg : ∀ z → 0ℚ ≤ z * z
sq-nonneg z with 0ℚ ≤? z
... | yes 0≤z =
  nonNegative⁻¹ (z * z) {{nonNeg*nonNeg⇒nonNeg z {{nonNegative 0≤z}} z {{nonNegative 0≤z}}}}
... | no ¬0≤z =
  nonNegative⁻¹ (z * z) {{nonPos*nonPos⇒nonNeg z {{nonPositive z≤0}} z {{nonPositive z≤0}}}}
  where
  z≤0 : z ≤ 0ℚ
  z≤0 = <⇒≤ (≰⇒> ¬0≤z)

-- The positive part is z or 0, so its square does not exceed z * z.
-- Match the decision as an argument: a with here would rewrite pos z
-- and disagree with the equality returned by pos-yes.
pos-sq≤sq : ∀ z → pos z * pos z ≤ z * z
pos-sq≤sq z = on-sign (0ℚ ≤? z)
  where
  on-sign : Dec (0ℚ ≤ z) → pos z * pos z ≤ z * z
  on-sign (yes 0≤z) = ≤-reflexive (cong (λ t → t * t) (pos-yes 0≤z))
  on-sign (no ¬0≤z) =
    ≤-trans (≤-reflexive (trans (cong (λ t → t * t) (pos-no ¬0≤z)) (*-zeroˡ 0ℚ)))
            (sq-nonneg z)

-- t ↦ t * t is monotone on the nonnegative ray.
sq-mono : ∀ {p q} → 0ℚ ≤ p → p ≤ q → p * p ≤ q * q
sq-mono {p} {q} 0≤p p≤q =
  ≤-trans (*-monoʳ-≤-nonNeg p {{nonNegative 0≤p}} p≤q)
          (*-monoˡ-≤-nonNeg q {{nonNegative 0≤q}} p≤q)
  where
  0≤q : 0ℚ ≤ q
  0≤q = ≤-trans 0≤p p≤q

-- (a + b)² expanded, with the cross term written as (a + a) * b.
expanded-square : ∀ a b → a * a + (a + a) * b + b * b ≡ (a + b) * (a + b)
expanded-square a b = sym (begin
  (a + b) * (a + b)
    ≡⟨ *-distribʳ-+ (a + b) a b ⟩
  a * (a + b) + b * (a + b)
    ≡⟨ cong₂ _+_ (*-distribˡ-+ a a b) (*-distribˡ-+ b a b) ⟩
  (a * a + a * b) + (b * a + b * b)
    ≡⟨ cong (λ t → (a * a + a * b) + (t + b * b)) (*-comm b a) ⟩
  (a * a + a * b) + (a * b + b * b)
    ≡⟨ +-assoc (a * a) (a * b) (a * b + b * b) ⟩
  a * a + (a * b + (a * b + b * b))
    ≡⟨ cong (λ t → a * a + t) (sym (+-assoc (a * b) (a * b) (b * b))) ⟩
  a * a + ((a * b + a * b) + b * b)
    ≡⟨ sym (+-assoc (a * a) (a * b + a * b) (b * b)) ⟩
  (a * a + (a * b + a * b)) + b * b
    ≡⟨ cong (λ t → (a * a + t) + b * b) (sym (*-distribʳ-+ b a a)) ⟩
  (a * a + (a + a) * b) + b * b
    ∎)
  where open ≡-Reasoning

≤-by-≡ : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a′ ≤ b′ → a ≤ b
≤-by-≡ refl refl h = h

-- Right-hand side when the positive part of x is zero.
private
  rhs-zero : ∀ x y → ¬ (0ℚ ≤ x) →
    pos x * pos x + (pos x + pos x) * y + y * y ≡ y * y
  rhs-zero x y ¬0≤x =
    trans (cong (λ a → a * a + (a + a) * y + y * y) (pos-no ¬0≤x))
          (trans (expanded-square 0ℚ y) (cong (λ t → t * t) (+-identityˡ y)))

  x-nonneg : ∀ x y → 0ℚ ≤ x →
    pos (x + y) * pos (x + y) ≤
    pos x * pos x + (pos x + pos x) * y + y * y
  x-nonneg x y 0≤x = ≤-by-≡ refl rhs≡ (pos-sq≤sq (x + y))
    where
    rhs≡ : pos x * pos x + (pos x + pos x) * y + y * y ≡ (x + y) * (x + y)
    rhs≡ = trans (cong (λ a → a * a + (a + a) * y + y * y) (pos-yes 0≤x))
                 (expanded-square x y)

  x-neg : ∀ x y → ¬ (0ℚ ≤ x) →
    pos (x + y) * pos (x + y) ≤
    pos x * pos x + (pos x + pos x) * y + y * y
  x-neg x y ¬0≤x = on-sum (0ℚ ≤? (x + y))
    where
    goal : Set
    goal = pos (x + y) * pos (x + y) ≤
           pos x * pos x + (pos x + pos x) * y + y * y
    s≤y : x + y ≤ y
    s≤y = ≤-trans (+-monoˡ-≤ y (<⇒≤ (≰⇒> ¬0≤x))) (≤-reflexive (+-identityˡ y))
    on-sum : Dec (0ℚ ≤ x + y) → goal
    on-sum (yes 0≤s) =
      ≤-by-≡ (cong (λ t → t * t) (pos-yes 0≤s)) (rhs-zero x y ¬0≤x) (sq-mono 0≤s s≤y)
    on-sum (no ¬0≤s) =
      ≤-by-≡ (trans (cong (λ t → t * t) (pos-no ¬0≤s)) (*-zeroˡ 0ℚ))
             (rhs-zero x y ¬0≤x)
             (sq-nonneg y)

pos-sum-square : ∀ x y →
  pos (x + y) * pos (x + y) ≤
  pos x * pos x + (pos x + pos x) * y + y * y
pos-sum-square x y = on-x (0ℚ ≤? x)
  where
  on-x : Dec (0ℚ ≤ x) →
    pos (x + y) * pos (x + y) ≤
    pos x * pos x + (pos x + pos x) * y + y * y
  on-x (yes 0≤x) = x-nonneg x y 0≤x
  on-x (no ¬0≤x) = x-neg x y ¬0≤x
