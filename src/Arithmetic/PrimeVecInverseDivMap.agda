{-# OPTIONS --safe --without-K #-}
-- A division map from the fractions over an ordered domain K into K itself.
--
-- `Arithmetic.PrimeVecWeightEv.DivMap` needs a map q : Frac K → T that respects ≈ and ⊞ and
-- sends nonnegative fractions (0 ≤ num·den) to nonnegative values.  When K carries a
-- reciprocal, d · d⁻¹ = 1 for d ≠ 0, the map q(n/d) = n·d⁻¹ is one.
-- The reciprocal is a parameter: `OrderedDomain` has none, and the radical field Rad
-- (Arithmetic.RadicalUnion) does not export one.
--
--   q-cong   n₁d₂ = n₂d₁ ⇒ n₁d₁⁻¹ = n₂d₂⁻¹
--   q-⊞      (n₁d₂ + n₂d₁)(d₁d₂)⁻¹ = n₁d₁⁻¹ + n₂d₂⁻¹    (inverses are unique)
--   q-P      0 ≤ nd ⇒ 0 ≤ n d⁻¹                        (n d⁻¹ = (nd)(d⁻¹)²)
module Arithmetic.PrimeVecInverseDivMap where

import Arithmetic.CroftonPrice as CP
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
import Arithmetic.PrimeVecWeightEv as W
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open CP.Frac

  -- a reciprocal on nonzero elements
  record Reciprocal : Set where
    field
      inv : ∀ d → d ≢ 0# → Carrier
      inv-r : ∀ d (nz : d ≢ 0#) → d * inv d nz ≡ 1#

  module _ (Rc : Reciprocal) where
    open Reciprocal Rc

    private
      Frac = CP.Frac K E
      I : Frac → Carrier
      I x = inv (den x) (den≢0 x)
      Ir : ∀ x → den x * I x ≡ 1#
      Ir x = inv-r (den x) (den≢0 x)

      *1 : ∀ a b → b ≡ 1# → a * b ≡ a
      *1 a b h = trans (cong (a *_) h) (solve 1 (λ a → (a :* con (+ 1)) := a) refl a)

      -- inverses are unique
      uniq : ∀ d (nz : d ≢ 0#) i → d * i ≡ 1# → i ≡ inv d nz
      uniq d nz i h = trans (sym (*1 i (d * inv d nz) (inv-r d nz)))
        (trans (solve 3 (λ i d j → (i :* (d :* j)) := ((d :* i) :* j)) refl i d (inv d nz))
          (trans (cong (_* inv d nz) h) (solve 1 (λ a → (con (+ 1) :* a) := a) refl (inv d nz))))

    divMap : W.DivMap K E K
    divMap = record
      { q = λ x → num x * I x
      ; q-cong = λ {x} {y} h → q-cong′ x y h
      ; q-⊞ = q-⊞′
      ; q-0 = *-zeroˡ _
      ; q-P = λ {x} px → q-P′ x px
      }
      where
      q-cong′ : ∀ x y → num x * den y ≡ num y * den x → num x * I x ≡ num y * I y
      q-cong′ x y h = trans (sym (*1 (num x * I x) (den y * I y) (Ir y)))
        (trans (solve 4 (λ a i d j → ((a :* i) :* (d :* j)) := ((a :* d) :* (i :* j))) refl (num x) (I x) (den y) (I y))
          (trans (cong (_* (I x * I y)) h)
            (trans (solve 4 (λ b d i j → ((b :* d) :* (i :* j)) := ((b :* j) :* (d :* i))) refl (num y) (den x) (I x) (I y))
              (*1 (num y * I y) (den x * I x) (Ir x)))))

      q-⊞′ : ∀ x y → (num x * den y + num y * den x) * inv (den x * den y) _ ≡ num x * I x + num y * I y
      q-⊞′ x y = trans (cong ((num x * den y + num y * den x) *_) (sym (uniq _ _ (I x * I y)
                  (trans (solve 4 (λ a b i j → ((a :* b) :* (i :* j)) := ((a :* i) :* (b :* j))) refl (den x) (den y) (I x) (I y))
                    (trans (cong (_* (den y * I y)) (Ir x)) (trans (cong (1# *_) (Ir y)) (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl)))))))
        (trans (solve 6 (λ a b c d i j → (((a :* d) :+ (c :* b)) :* (i :* j)) := (((a :* i) :* (d :* j)) :+ ((c :* j) :* (b :* i)))) refl
                  (num x) (den x) (num y) (den y) (I x) (I y))
          (cong₂ _+_ (*1 (num x * I x) (den y * I y) (Ir y)) (*1 (num y * I y) (den x * I x) (Ir x))))

      q-P′ : ∀ x → 0# ≤ num x * den x → 0# ≤ num x * I x
      q-P′ x px = subst′ (mul⁺ px (square≥0 (I x)))
        where
        subst′ : 0# ≤ (num x * den x) * (I x * I x) → 0# ≤ num x * I x
        subst′ h = ≤-trans h (≤-reflexive (trans
          (solve 4 (λ a d i j → ((a :* d) :* (i :* j)) := ((a :* i) :* (d :* j))) refl (num x) (den x) (I x) (I x))
          (*1 (num x * I x) (den x * I x) (Ir x))))
