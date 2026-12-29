{-# OPTIONS --safe --without-K #-}
-- One step of a positive-part square recurrence.
--
-- For a list of rational pairs (x , y), pos q is q when 0 ≤ q and 0
-- otherwise. Write Σ for foldr _+_ 0ℚ, and
--
--   cross = Σ (pos x * y),
--   grow  = Σ (pos (x + y) * pos (x + y)),
--   base  = Σ (pos x * pos x),
--   sq    = Σ (y * y).
--
-- PositivePartSquare.pos-sum-square bounds each summand of grow by
-- pos x * pos x + (pos x + pos x) * y + y * y. The middle term equals
-- (pos x * y) + (pos x * y). Summing therefore gives
-- grow ≤ base + (cross + cross) + sq. Doubling a nonpositive rational
-- stays nonpositive, so cross ≤ 0 removes that summand:
-- grow ≤ base + sq.

module Arithmetic.PositiveIncrement where

open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties
  using ( +-assoc; +-comm; +-identityˡ; +-identityʳ
        ; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤
        ; *-distribʳ-+
        ; ≤-refl; ≤-reflexive; ≤-trans
        )
open import Arithmetic.PositivePartSquare using (pos; pos-sum-square)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open ≡-Reasoning

-- Σ, as a right fold of addition.
sum : List ℚ → ℚ
sum = foldr _+_ 0ℚ

cross-at : ℚ × ℚ → ℚ
cross-at (x , y) = pos x * y

grow-at : ℚ × ℚ → ℚ
grow-at (x , y) = pos (x + y) * pos (x + y)

base-at : ℚ × ℚ → ℚ
base-at (x , y) = pos x * pos x

sq-at : ℚ × ℚ → ℚ
sq-at (x , y) = y * y

-- The cross term of pos-sum-square.
span-at : ℚ × ℚ → ℚ
span-at (x , y) = (pos x + pos x) * y

cross : List (ℚ × ℚ) → ℚ
cross ps = sum (map cross-at ps)

grow : List (ℚ × ℚ) → ℚ
grow ps = sum (map grow-at ps)

base : List (ℚ × ℚ) → ℚ
base ps = sum (map base-at ps)

sq : List (ℚ × ℚ) → ℚ
sq ps = sum (map sq-at ps)

-- (pos x + pos x) * y = (pos x * y) + (pos x * y).
span-double : ∀ p → span-at p ≡ cross-at p + cross-at p
span-double (x , y) = *-distribʳ-+ y (pos x) (pos x)

-- Doubling preserves nonpositivity.
double-nonpos : ∀ q → q ≤ 0ℚ → q + q ≤ 0ℚ
double-nonpos q q≤0 =
  ≤-trans (+-mono-≤ q≤0 q≤0) (≤-reflexive (+-identityˡ 0ℚ))

private
  -- (a + b) + (c + d) = (a + c) + (b + d).
  +-merge : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  +-merge a b c d = begin
    (a + b) + (c + d)  ≡⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d))  ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d)  ≡⟨ cong (λ t → a + (t + d)) (+-comm b c) ⟩
    a + ((c + b) + d)  ≡⟨ cong (a +_) (+-assoc c b d) ⟩
    a + (c + (b + d))  ≡⟨ sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d)  ∎

  sum-cong : ∀ {f g : ℚ × ℚ → ℚ} ps → (∀ p → f p ≡ g p) →
             sum (map f ps) ≡ sum (map g ps)
  sum-cong []       _ = refl
  sum-cong (p ∷ ps) h = cong₂ _+_ (h p) (sum-cong ps h)

  -- Σ (f + g) = Σ f + Σ g.
  sum-+ : ∀ (f g : ℚ × ℚ → ℚ) ps →
          sum (map (λ p → f p + g p) ps) ≡ sum (map f ps) + sum (map g ps)
  sum-+ f g [] = sym (+-identityˡ 0ℚ)
  sum-+ f g (p ∷ ps) = begin
    (f p + g p) + sum (map (λ q → f q + g q) ps)
      ≡⟨ cong (λ t → (f p + g p) + t) (sum-+ f g ps) ⟩
    (f p + g p) + (sum (map f ps) + sum (map g ps))
      ≡⟨ +-merge (f p) (g p) (sum (map f ps)) (sum (map g ps)) ⟩
    (f p + sum (map f ps)) + (g p + sum (map g ps)) ∎

  sum-mono : ∀ {f g : ℚ × ℚ → ℚ} ps → (∀ p → f p ≤ g p) →
             sum (map f ps) ≤ sum (map g ps)
  sum-mono []       _ = ≤-refl
  sum-mono (p ∷ ps) h = +-mono-≤ (h p) (sum-mono ps h)

  -- A nonpositive middle summand drops out of (a + b) + c.
  drop-nonpos : ∀ a b c → b ≤ 0ℚ → (a + b) + c ≤ a + c
  drop-nonpos a b c b≤0 =
    ≤-trans (+-monoˡ-≤ c (+-monoʳ-≤ a b≤0))
            (≤-reflexive (cong (λ t → t + c) (+-identityʳ a)))

  expanded : ℚ × ℚ → ℚ
  expanded p = (base-at p + span-at p) + sq-at p

  one≤ : ∀ p → grow-at p ≤ expanded p
  one≤ (x , y) = pos-sum-square x y

  -- Σ (pos x + pos x) * y = cross + cross.
  span-sum : ∀ ps → sum (map span-at ps) ≡ cross ps + cross ps
  span-sum ps = trans (sum-cong ps span-double) (sum-+ cross-at cross-at ps)

  expanded-sum : ∀ ps →
    sum (map expanded ps) ≡ (base ps + sum (map span-at ps)) + sq ps
  expanded-sum ps =
    trans (sum-+ (λ p → base-at p + span-at p) sq-at ps)
          (cong (λ t → t + sq ps) (sum-+ base-at span-at ps))

-- A nonpositive cross sum drops out of the summed positive-part squares.
cross-drops : ∀ ps → cross ps ≤ 0ℚ → grow ps ≤ base ps + sq ps
cross-drops ps c≤0 =
  ≤-trans (sum-mono ps one≤)
    (≤-trans (≤-reflexive (expanded-sum ps))
      (drop-nonpos (base ps) (sum (map span-at ps)) (sq ps)
        (≤-trans (≤-reflexive (span-sum ps))
                 (double-nonpos (cross ps) c≤0))))
