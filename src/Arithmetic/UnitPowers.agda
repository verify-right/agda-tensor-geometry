{-# OPTIONS --safe --without-K #-}
-- Signed powers of a supplied unit, for the local weights of Eto A.2.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.UnitPowers {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (zero; suc)
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_])
import Data.Integer.Properties as P
import Relation.Binary.PropositionalEquality as E
open import Data.Product.Base using (proj₁; proj₂)
open import Polynomial.UnitNodeVanishing R using (Unit)
open import Arithmetic.VandermondeInverse R using (pw)

module At (t : Carrier) (u : Unit t) where
  private
    v = proj₁ u

  signed : ℤ → Carrier
  signed (+ n) = pw t n
  signed -[1+ n ] = pw v (suc n)

  private
    up : ∀ a → signed (Z.suc a) ≈ t * signed a
    up (+ n) = refl
    up -[1+ zero ] = sym (trans (sym (*-assoc t v 1#))
      (trans (*-cong (proj₂ u) refl) (*-identityˡ _)))
    up -[1+ suc n ] = sym (trans (sym (*-assoc t v (pw v (suc n))))
      (trans (*-cong (proj₂ u) refl) (*-identityˡ _)))

    down : ∀ a → signed (Z.pred a) ≈ v * signed a
    down a = trans (sym (*-identityˡ _))
      (trans (*-cong (sym (trans (*-comm v t) (proj₂ u))) refl)
        (trans (*-assoc v t _) (*-cong refl
          (trans (sym (up (Z.pred a))) (reflexive (E.cong signed (P.suc-pred a)))))))

  additive : ∀ a b → signed (a Z.+ b) ≈ signed a * signed b
  additive (+ zero) b = trans (reflexive (E.cong signed (P.+-identityˡ b)))
    (sym (*-identityˡ _))
  additive (+ suc n) b = trans (reflexive (E.cong signed (P.suc-+ n b)))
    (trans (up (+ n Z.+ b)) (trans (*-cong refl (additive (+ n) b)) (sym (*-assoc t _ _))))
  additive -[1+ zero ] b = trans (down b) (*-cong (sym (*-identityʳ v)) refl)
  additive -[1+ suc n ] b = trans (reflexive (E.cong signed
    (E.trans
      (E.cong (λ a → a Z.+ b) (P.neg-suc (suc n)))
      (P.pred-+ -[1+ n ] b))))
    (trans (down (-[1+ n ] Z.+ b)) (trans (*-cong refl (additive -[1+ n ] b)) (sym (*-assoc v _ _))))
