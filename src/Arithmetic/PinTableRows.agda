{-# OPTIONS --safe --without-K #-}
-- ε-relaxed rows of the pin table in terms of the values of the coordinates
-- (rows of Arithmetic.PinTableSystem; evaluation by Arithmetic.FarkasLinRows.dot-lin3).
-- Each lemma takes the values a, b, c of the coordinates with equations lookup x i ≡ a.
module Arithmetic.PinTableRows where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_)
open import Data.Rational.Properties using (≤-trans; ≤-reflexive; +-mono-≤; ≤-refl)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂) renaming (trans to ≡-trans)

open import Arithmetic.FarkasLinRows
open import Arithmetic.FarkasRobust using (SatRelax)

private
  e-a : ∀ a → 1ℚ * a + (0ℚ * a + 0ℚ * a) ≡ a
  e-a = solve-∀
  e-na : ∀ a → (- 1ℚ) * a + (0ℚ * a + 0ℚ * a) ≡ - a
  e-na = solve-∀
  e-d : ∀ a b → 1ℚ * a + ((- 1ℚ) * b + 0ℚ * a) ≡ a + - b
  e-d = solve-∀
  e-s1 : ∀ a b c → 1ℚ * a + (1ℚ * b + (- 1ℚ) * c) ≡ (a + b) + - c
  e-s1 = solve-∀
  e-s2 : ∀ a b c → (- 1ℚ) * a + ((- 1ℚ) * b + 1ℚ * c) ≡ c + - (a + b)
  e-s2 = solve-∀

  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a' b b' c c'} → a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
  cong₃ f refl refl refl = refl

module _ {n} (x : Vec ℚ n) (e : ℚ) where

  relax-up : ∀ i {a} b → lookup x i ≡ a → a ≤ b + e → SatRelax e x (row3 1ℚ i 0ℚ i 0ℚ i b)
  relax-up i {a} b eq h = relax-row3 1ℚ i 0ℚ i 0ℚ i b e x
    (≤-trans (≤-reflexive (≡-trans (cong (λ z → 1ℚ * z + (0ℚ * z + 0ℚ * z)) eq) (e-a a))) h)

  relax-lo : ∀ i {a} b → lookup x i ≡ a → - a ≤ b + e → SatRelax e x (row3 (- 1ℚ) i 0ℚ i 0ℚ i b)
  relax-lo i {a} b eq h = relax-row3 (- 1ℚ) i 0ℚ i 0ℚ i b e x
    (≤-trans (≤-reflexive (≡-trans (cong (λ z → (- 1ℚ) * z + (0ℚ * z + 0ℚ * z)) eq) (e-na a))) h)

  relax-diff : ∀ i j {a c} b → lookup x i ≡ a → lookup x j ≡ c → a + - c ≤ b + e
             → SatRelax e x (row3 1ℚ i (- 1ℚ) j 0ℚ i b)
  relax-diff i j {a} {c} b ea ec h = relax-row3 1ℚ i (- 1ℚ) j 0ℚ i b e x
    (≤-trans (≤-reflexive (≡-trans (cong₂ (λ z w → 1ℚ * z + ((- 1ℚ) * w + 0ℚ * z)) ea ec) (e-d a c))) h)

  relax-sum1 : ∀ i j k {a b c} r → lookup x i ≡ a → lookup x j ≡ b → lookup x k ≡ c
             → (a + b) + - c ≤ r + e → SatRelax e x (row3 1ℚ i 1ℚ j (- 1ℚ) k r)
  relax-sum1 i j k {a} {b} {c} r ea eb ec h = relax-row3 1ℚ i 1ℚ j (- 1ℚ) k r e x
    (≤-trans (≤-reflexive (≡-trans (cong₃ (λ z w u → 1ℚ * z + (1ℚ * w + (- 1ℚ) * u)) ea eb ec) (e-s1 a b c))) h)

  relax-sum2 : ∀ i j k {a b c} r → lookup x i ≡ a → lookup x j ≡ b → lookup x k ≡ c
             → c + - (a + b) ≤ r + e → SatRelax e x (row3 (- 1ℚ) i (- 1ℚ) j 1ℚ k r)
  relax-sum2 i j k {a} {b} {c} r ea eb ec h = relax-row3 (- 1ℚ) i (- 1ℚ) j 1ℚ k r e x
    (≤-trans (≤-reflexive (≡-trans (cong₃ (λ z w u → (- 1ℚ) * z + ((- 1ℚ) * w + 1ℚ * u)) ea eb ec) (e-s2 a b c))) h)
