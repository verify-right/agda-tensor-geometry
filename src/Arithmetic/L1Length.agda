{-# OPTIONS --safe --without-K #-}
-- The taxicab length ‖(x,y)‖₁ = |x| + |y| satisfies the length laws of
-- Arithmetic.LengthLaws, is defined for every vector, and is homogeneous
-- (Arithmetic.LengthHomogeneity). Unlike the Euclidean length it needs no
-- square roots, so the perimeter theorems that use only the length laws
-- (Arithmetic.ClipChord, Arithmetic.ClipPerimeter) apply to every rational
-- polygon with no side condition.
module Arithmetic.L1Length where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; ∣_∣; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  lem : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  lem = solve-∀

  abs : ∀ t x → 0ℚ ≤ t → ∣ t * x ∣ ≡ t * ∣ x ∣
  abs t x 0≤t = trans (Q.∣p*q∣≡∣p∣*∣q∣ t x) (cong (_* ∣ x ∣) (Q.0≤p⇒∣p∣≡p 0≤t))

ℓ¹ : LengthLaws ℚ-group
ℓ¹ = record
  { IsLen = λ { (x , y) a → a ≡ ∣ x ∣ + ∣ y ∣ }
  ; len-nonneg = λ { {x , y} refl → Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ)))
                                      (Q.+-mono-≤ (Q.0≤∣p∣ x) (Q.0≤∣p∣ y)) }
  ; len-unique = λ { refl refl → refl }
  ; len-zero = refl
  ; len-neg = λ { {x , y} refl → cong₂ _+_ (sym (Q.∣-p∣≡∣p∣ x)) (sym (Q.∣-p∣≡∣p∣ y)) }
  ; len-triangle = λ { {x , y} {z , w} refl refl refl →
      Q.≤-trans (Q.+-mono-≤ (Q.∣p+q∣≤∣p∣+∣q∣ x z) (Q.∣p+q∣≤∣p∣+∣q∣ y w))
                (Q.≤-reflexive (sym (lem (∣ x ∣) (∣ y ∣) (∣ z ∣) (∣ w ∣)))) }
  }

ℓ¹-total : ∀ v → ∃ λ a → LengthLaws.IsLen ℓ¹ v a
ℓ¹-total (x , y) = ∣ x ∣ + ∣ y ∣ , refl

ℓ¹-homogeneous : Homogeneous ℚ-group ℓ¹ ℚ-scaling
ℓ¹-homogeneous = record { scale-len = λ { {t} {x , y} 0≤t refl →
  trans (Q.*-distribˡ-+ t ∣ x ∣ ∣ y ∣) (sym (cong₂ _+_ (abs t x 0≤t) (abs t y 0≤t))) } }
