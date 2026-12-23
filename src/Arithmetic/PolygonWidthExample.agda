{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.PolygonWidth with the ℓ¹ length |x| + |y| on ℚ².
-- The ℓ¹ norm satisfies the length laws and is total, so the Euclidean norm
-- (which needs radicals) is not required to run the construction.
module Arithmetic.PolygonWidthExample where

open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.PolygonBody using (seg)
open import Arithmetic.PolygonSum using (_⊞_)
open import Arithmetic.PolygonWidth
open import Arithmetic.ProjectionChain using (edges)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; ∣_∣; _≤_; ½)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  n1 : ℚ × ℚ → ℚ
  n1 (x , y) = ∣ x ∣ + ∣ y ∣

  rearr : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  rearr = solve-∀

L1Lengths : LengthLaws ℚ-group
L1Lengths = record
  { IsLen = λ v a → a ≡ n1 v
  ; len-nonneg = λ { {x , y} refl → Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (Q.0≤∣p∣ x) (Q.0≤∣p∣ y)) }
  ; len-unique = λ { refl refl → refl }
  ; len-zero = refl
  ; len-neg = λ { {x , y} refl → cong₂ _+_ (sym (Q.∣-p∣≡∣p∣ x)) (sym (Q.∣-p∣≡∣p∣ y)) }
  ; len-triangle = λ { {x , y} {x′ , y′} refl refl refl →
      Q.≤-trans (Q.+-mono-≤ (Q.∣p+q∣≤∣p∣+∣q∣ x x′) (Q.∣p+q∣≤∣p∣+∣q∣ y y′)) (Q.≤-reflexive (rearr (∣ x ∣) (∣ x′ ∣) (∣ y ∣) (∣ y′ ∣))) }
  }

-- The anonymous module of PolygonWidth, applied to the ℓ¹ data.
private
  e₁ : ℚ × ℚ
  e₁ = 1ℚ , 1ℚ

segW : width ℚ-group L1Lengths ℚ-scaling ℚ-distrib n1 (λ e → refl) (seg e₁) ≡ 1ℚ + 1ℚ
segW = segment-width ℚ-group L1Lengths ℚ-scaling ℚ-distrib n1 (λ e → refl) {e₁} {1ℚ + 1ℚ} refl

-- R27 on the segment [0,e₁]: the width is half of the perimeter 2ℓ(e₁) + 0.
r27 : width ℚ-group L1Lengths ℚ-scaling ℚ-distrib n1 (λ e → refl) (seg e₁) ≡ ½ * (n1 e₁ + (n1 (- 1ℚ , - 1ℚ) + 0ℚ))
r27 = R27-polygon ℚ-group L1Lengths ℚ-scaling ℚ-distrib n1 (λ e → refl) (seg e₁)
        (perF-Per ℚ-group L1Lengths ℚ-scaling ℚ-distrib n1 (λ e → refl) (edges (seg e₁)))
