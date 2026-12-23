{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.RadicalOrder and Arithmetic.RadicalLength with d = 2.
module Arithmetic.RadicalLengthExample where

open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.RadicalIndep using (indep-ℚ)
open import Arithmetic.RadicalIndepExample using (sqrt2-irrational)
open import Arithmetic.RadicalLength
open import Arithmetic.RadicalOrder
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.Squarefree using (sf)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _<_; _≤_; Positive; NonNegative)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

two : ℚ
two = ℕ→ℚ (sf 2 (λ ()))

0<two : 0ℚ < two
0<two = Q.positive⁻¹ two {{_}}

open Order two 0<two sqrt2-irrational
open Over two 0<two sqrt2-irrational

private
  ge0 : ∀ {p} → .{{_ : NonNegative p}} → 0ℚ ≤ p
  ge0 {p} = Q.nonNegative⁻¹ p

  isLeft : {A B : Set} → A ⊎ B → Set
  isLeft (inj₁ _) = ⊤
  isLeft (inj₂ _) = ⊥

-- Sign table: √2 > 0, 2 − √2 > 0, 1 − √2 < 0, −3 + 2√2 < 0 (8 < 9), −2 + 2√2 > 0.
sqrt2-pos : isLeft (total-NN (0ℚ , 1ℚ))
sqrt2-pos = tt

two-minus-sqrt2-pos : isLeft (total-NN (two , - 1ℚ))
two-minus-sqrt2-pos = tt

one-minus-sqrt2-neg : isLeft (total-NN (1ℚ , - 1ℚ)) → ⊥
one-minus-sqrt2-neg h = h

twice-sqrt2-minus-three-neg : isLeft (total-NN (- (1ℚ + 1ℚ + 1ℚ) , two)) → ⊥
twice-sqrt2-minus-three-neg h = h

-- ‖(1,1)‖ = √2 = (0,1), ‖(−1,0)‖ = 1, ‖(0,1)‖ = 1.
len₁ : IsLenR (1ℚ , 1ℚ) (0ℚ , 1ℚ)
len₁ = mkLen (inj₂ (ge0 , ge0)) refl

len₂ : IsLenR (- 1ℚ , 0ℚ) (1ℚ , 0ℚ)
len₂ = mkLen (inj₁ (ge0 , ge0)) refl

len₃ : IsLenR (0ℚ , 1ℚ) (1ℚ , 0ℚ)
len₃ = mkLen (inj₁ (ge0 , ge0)) refl

-- Minkowski: ‖(0,1)‖ ≤ ‖(1,1)‖ + ‖(−1,0)‖, i.e. 1 ≤ √2 + 1.
minkowski : (1ℚ , 0ℚ) ≤R ((0ℚ , 1ℚ) ⊕ (1ℚ , 0ℚ))
minkowski = LengthLaws.len-triangle radicalLengths {(1ℚ , 1ℚ)} {(- 1ℚ , 0ℚ)} len₁ len₂ len₃

-- Strictness: ‖(1,1) + (1,−1)‖ = ‖(2,0)‖ = 2 differs from √2 + √2 = 2√2.
len₄ : IsLenR (1ℚ , - 1ℚ) (0ℚ , 1ℚ)
len₄ = mkLen (inj₂ (ge0 , ge0)) refl

len₅ : IsLenR (two , 0ℚ) (two , 0ℚ)
len₅ = mkLen (inj₁ (ge0 , ge0)) refl

cross≢0 : (1ℚ * (- 1ℚ) + - (1ℚ * 1ℚ)) ≡ 0ℚ → ⊥
cross≢0 ()

strict-example : (two , 0ℚ) ≡ (0ℚ , 1ℚ) ⊕ (0ℚ , 1ℚ) → ⊥
strict-example e = cross≢0 (strict-minkowski {1ℚ} {1ℚ} {1ℚ} {(- 1ℚ)} {(0ℚ , 1ℚ)} {(0ℚ , 1ℚ)} {(two , 0ℚ)} len₁ len₄ len₅ e)
