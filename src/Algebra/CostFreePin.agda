{-# OPTIONS --safe --without-K #-}
-- A lower bound uniform along an orbit of a free generator survives
-- pinning that generator. No cancellation in the original order is used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation
module Algebra.CostFreePin {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open CommutativeMonoid M using (Carrier; _∙_)
open Saturation M R
open CostRelation R using (C)
open import Algebra.CostPSaturation M R using (Wit; wit; npow; module PSat)
open import Algebra.AsymptoticCostRelation using (module NatLemmas)
open NatLemmas M using (nq; nq-nn)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; -_; _≤_; positive)
open import Data.Rational.Properties
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (sym; refl; trans; cong)

module _ {a : Carrier} {s : ℚ} (lb : LowerBound a s) (free : C a 0ℚ) where
  private module P = PSat lb free
  open import Algebra.CostSatLift M P.saturationP using (lb-lift)

  persist : ∀ {x t} → (∀ n → LowerBound (x ∙ npow n a) t) →
    Saturation.LowerBound M P.saturationP x t
  persist {x} {t} orbit = lb-lift {z = x} {s = t} closed
    where
    bound : ∀ u → Wit a x u → t ≤ u
    bound u (wit n r lower h) = ≤-trans (orbit n _ h)
      (≤-trans (+-mono-≤ (≤-refl {u}) (*-monoˡ-≤-nonNeg (nq n) {{nq-nn n}}
        (lower 0ℚ (C⇒H {a} {0ℚ} free))))
        (≤-reflexive (trans (cong (u +_) (*-zeroʳ (nq n))) (+-identityʳ u))))

    closed : ∀ u → P.Hp x u → t ≤ u
    closed u hu with t ≤? u
    ... | yes le = le
    ... | no bad with <-dense (≰⇒> bad)
    ...   | v , uv , vt = ⊥-elim (hu (v + - u)
      {{positive (≤-<-trans (≤-reflexive (sym (+-inverseʳ u))) (+-mono-<-≤ uv (≤-refl { - u })))}}
      (λ w → <-irrefl refl (≤-<-trans (≤-trans (bound _ w)
        (≤-reflexive (trans (cong (u +_) (+-comm v (- u)))
          (trans (sym (+-assoc u (- u) v)) (trans (cong (_+ v) (+-inverseʳ u)) (+-identityˡ v)))))) vt)))
