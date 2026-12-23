{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ConvexMap for the doubling map x ↦ 2x on ℚ²: the double of
-- a one-point hull lies in the hull of the doubled point.
module Arithmetic.ConvexMapExample where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.ConvexMap
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; trans)

open QModule QPlane

two : ℚ
two = 1ℚ + 1ℚ

double : LinearMap QPlane QPlane
double = record
  { T = two ⊙_
  ; T-⊕ = λ { (a , b) (c , d) → cong₂ _,_ (Q.*-distribˡ-+ two a c) (Q.*-distribˡ-+ two b d) }
  ; T-⊙ = λ s → λ { (a , b) → cong₂ _,_ (comm s two a) (comm s two b) }
  }
  where comm : ∀ s t a → t * (s * a) ≡ s * (t * a)
        comm = solve-∀

open Maps QPlane QPlane double

doubled : ∀ {W x} → Calc.Conv QPlane W x → Calc.Conv QPlane (Img W) (two ⊙ x)
doubled = conv-map⁺ _
