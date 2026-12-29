{-# OPTIONS --safe --without-K #-}
-- A different target may win at each price.
module Arithmetic.TropicalComparison where

open import Arithmetic.MonomialCone
open import Arithmetic.MonomialDuality
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec)
open import Data.Rational.Base using (ℚ; _<_; _≤_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst₂)
open import Data.Empty using (⊥-elim)

private variable d : ℕ

Winner : List (Rule d) → Vec ℚ d → Set
Winner T t = ∃ λ u → ∃ λ v → (u , v) ∈ T × price t u ≤ price t v

Covered : List (Rule d) → List (Rule d) → Set
Covered S T = ∀ t → Valid S t → Winner T t

private
  Loss : ℕ → ℚ → ℚ → Set
  Loss zero a b = b ≤ a
  Loss (suc _) a b = b < a

  merge : ∀ i j {a b c e} → Loss i a b → Loss j c e →
    Loss (i Data.Nat.Base.+ j) (a Data.Rational.Base.+ c) (b Data.Rational.Base.+ e)
  merge zero zero = Q.+-mono-≤
  merge zero (suc _) = Q.+-mono-≤-<
  merge (suc _) zero = Q.+-mono-<-≤
  merge (suc _) (suc _) = Q.+-mono-<

  scan : ∀ {T : List (Rule d)} {k u v} (t : Vec ℚ d) → Batch T k u v →
    Winner T t ⊎ Loss k (price t u) (price t v)
  scan t none = inj₂ Q.≤-refl
  scan {u = u} {v} t (single m) with price t u Q.≤? price t v
  ... | yes h = inj₁ (u , v , m , h)
  ... | no h = inj₂ (Q.≰⇒> h)
  scan t (both {k} {l} {p} {q} {r} {s} a b) with scan t a | scan t b
  ... | inj₁ w | _ = inj₁ w
  ... | _ | inj₁ w = inj₁ w
  ... | inj₂ x | inj₂ y = inj₂ (subst₂ (Loss (k Data.Nat.Base.+ l))
    (sym (price-∙ t p r)) (sym (price-∙ t q s))
    (merge k l {price t p} {price t q} {price t r} {price t s} x y))

cover : ∀ {S T : List (Rule d)} → Balance S T → Covered S T
cover b t h with scan t (Balance.targets b)
... | inj₁ w = w
... | inj₂ lt = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans
  (subst₂ _<_ (sym (price-∙ t (Balance.P b) (Balance.V′ b)))
    (sym (price-∙ t (Balance.P b) (Balance.U b)))
    (Q.+-monoʳ-< (price t (Balance.P b)) lt))
  (sound {t = t} h (catalyse b))))

balance-cover : ∀ {S T : List (Rule d)} → Covered S T → Balance S T
balance-cover {S = S} {T} all with decide S T
... | inj₂ b = b
... | inj₁ (t , valid , reject) with all t valid
...   | u , v , m , h = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans (reject m) h))
