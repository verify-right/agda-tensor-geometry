{-# OPTIONS --safe --without-K #-}
-- One positive-part step under a uniform bound on the second coordinate.
--
-- Let B be a rational with 0 ≤ B, and suppose every pair (x , y) in a
-- list ps satisfies -B ≤ y and y ≤ B. Then y * y ≤ B * B: the absolute
-- value ∣y∣ is y or -y, both are at most B, and t ↦ t * t is monotone
-- on the nonnegative ray. Summing one such bound per pair gives
--
--   sq ps ≤ n * (B * B),
--
-- where n is the length of ps, read as a rational by (+ length) / 1.
-- PositiveIncrement.cross-drops then drops a nonpositive cross sum:
--
--   cross ps ≤ 0 → grow ps ≤ base ps + n * (B * B).
--
-- This is a single step. It does not iterate the recurrence.

module Arithmetic.PositiveBound where

open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _+_; _*_; _≤_; _/_; ∣_∣; mkℚ)
open import Data.Rational.Properties
  using ( +-comm; +-mono-≤; +-monoʳ-≤
        ; *-identityˡ; *-zeroˡ; *-distribʳ-+
        ; ≤-reflexive; ≤-trans
        ; neg-antimono-≤; +-0-group
        ; 0≤∣p∣; 0≤p⇒∣p∣≡p; ∣p∣≡p∨∣p∣≡-p; ∣p*q∣≡∣p∣*∣q∣
        ; normalize-coprime
        )
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Arithmetic.PositiveIncrement using (cross; grow; base; sq; cross-drops)
open import Arithmetic.PositivePartSquare using (sq-nonneg; sq-mono)
open import Data.Nat.Coprimality as C using (1-coprimeTo)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

import Algebra.Properties.Group as GroupProperties
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP

open ≡-Reasoning

-- The image of a natural number in ℚ.
natℚ : ℕ → ℚ
natℚ n = (+ n) / 1

-- The second coordinate lies in [-B , B].
InBound : ℚ → ℚ × ℚ → Set
InBound B (_ , y) = (- B ≤ y) × (y ≤ B)

private
  open GroupProperties +-0-group using (⁻¹-involutive)

  -- Negation is an involution on ℚ.
  neg-involutive : ∀ p → - (- p) ≡ p
  neg-involutive = ⁻¹-involutive

  -- -B ≤ y rearranges to -y ≤ B.
  neg-to : ∀ {B y} → - B ≤ y → - y ≤ B
  neg-to {B} lo = subst (- _ ≤_) (neg-involutive B) (neg-antimono-≤ lo)

  -- Both y and -y are at most B, and ∣y∣ is one of them.
  abs-≤ : ∀ {B y} → - B ≤ y → y ≤ B → ∣ y ∣ ≤ B
  abs-≤ {B} {y} lo hi = on (∣p∣≡p∨∣p∣≡-p y)
    where
    on : ∣ y ∣ ≡ y ⊎ ∣ y ∣ ≡ - y → ∣ y ∣ ≤ B
    on (inj₁ eq) = subst (_≤ B) (sym eq) hi
    on (inj₂ eq) = subst (_≤ B) (sym eq) (neg-to lo)

  -- (+ n) / 1 is already reduced: the denominator is 1.
  nat-mk : ∀ n → natℚ n ≡ mkℚ (+ n) 0 (C.sym (1-coprimeTo n))
  nat-mk n = normalize-coprime (C.sym (1-coprimeTo n))

  -- (+ n) * 1 + 1 * 1 = + (suc n), as integers.
  num-suc : ∀ n → (+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1) ≡ + suc n
  num-suc n = begin
    (+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1)
      ≡⟨ cong₂ ℤ._+_ (ℤP.*-identityʳ (+ n)) (ℤP.*-identityʳ (+ 1)) ⟩
    (+ n) ℤ.+ (+ 1)
      ≡⟨ cong +_ (ℕP.+-comm n 1) ⟩
    + suc n ∎

  -- natℚ (suc n) = natℚ n + 1.
  nat-suc : ∀ n → natℚ (suc n) ≡ natℚ n + 1ℚ
  nat-suc n = begin
    natℚ (suc n) ≡⟨ sym (cong (_/ 1) (num-suc n)) ⟩
    ((+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1)) / 1
      ≡⟨ sym (sum-red n) ⟩
    mkℚ (+ n) 0 cₙ + mkℚ (+ 1) 0 c₁
      ≡⟨ cong₂ _+_ (sym (nat-mk n)) (sym (nat-mk 1)) ⟩
    natℚ n + natℚ 1 ∎
    where
    cₙ = C.sym (1-coprimeTo n)
    c₁ = C.sym (1-coprimeTo 1)
    sum-red : ∀ n →
      mkℚ (+ n) 0 (C.sym (1-coprimeTo n)) + mkℚ (+ 1) 0 (C.sym (1-coprimeTo 1))
      ≡ ((+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1)) / 1
    sum-red _ = refl

  -- M + n M = (n + 1) M.
  scale-suc : ∀ n M → M + natℚ n * M ≡ natℚ (suc n) * M
  scale-suc n M = begin
    M + natℚ n * M
      ≡⟨ cong (_+ (natℚ n * M)) (sym (*-identityˡ M)) ⟩
    1ℚ * M + natℚ n * M
      ≡⟨ sym (*-distribʳ-+ M 1ℚ (natℚ n)) ⟩
    (1ℚ + natℚ n) * M
      ≡⟨ cong (_* M) (sym (trans (nat-suc n) (+-comm (natℚ n) 1ℚ))) ⟩
    natℚ (suc n) * M ∎

-- If 0 ≤ B and -B ≤ y ≤ B, then y * y ≤ B * B.
sq-bound : ∀ {B y} → 0ℚ ≤ B → - B ≤ y → y ≤ B → y * y ≤ B * B
sq-bound {B} {y} _ lo hi =
  ≤-trans (≤-reflexive sq≡abs) (sq-mono (0≤∣p∣ y) (abs-≤ lo hi))
  where
  sq≡abs : y * y ≡ ∣ y ∣ * ∣ y ∣
  sq≡abs = trans (sym (0≤p⇒∣p∣≡p (sq-nonneg y))) (∣p*q∣≡∣p∣*∣q∣ y y)

-- At most one B * B for each pair.
sq-count : ∀ {B} ps → 0ℚ ≤ B → All (InBound B) ps →
           sq ps ≤ natℚ (length ps) * (B * B)
sq-count {B} [] _ [] = ≤-reflexive (sym (*-zeroˡ (B * B)))
sq-count {B} ((_ , y) ∷ ps) 0≤B ((lo , hi) ∷ hs) =
  ≤-trans (+-mono-≤ (sq-bound 0≤B lo hi) (sq-count ps 0≤B hs))
          (≤-reflexive (scale-suc (length ps) (B * B)))

-- A nonpositive cross sum and a uniform bound on y give the one-step growth.
grow-bound : ∀ {B} ps → 0ℚ ≤ B → All (InBound B) ps → cross ps ≤ 0ℚ →
             grow ps ≤ base ps + natℚ (length ps) * (B * B)
grow-bound ps 0≤B bd c≤0 =
  ≤-trans (cross-drops ps c≤0)
          (+-monoʳ-≤ (base ps) (sq-count ps 0≤B bd))
