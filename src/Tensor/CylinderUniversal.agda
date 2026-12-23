{-# OPTIONS --safe --without-K #-}
-- Every function is a sum of |X₂| products of cylinders when T ≥ 2 (paper 161, §1: every function is a sum with Λ = n/T).
--
-- Block 2 (index 1) has a finite, duplicate-free enumeration `vals` with decidable equality.  For each value v one term:
--     h_{v,1}(x) = [x₂ = v]        (ignores block 1),
--     h_{v,2}(x) = f(x₁, v, x₃…)   (ignores block 2),   all other factors 1.
-- Then Σ_v [x₂ = v]·f(x₁,v,x₃…) = f(x).  The point `ins v rest` is rebuilt from the other blocks, so f must respect pointwise
-- equality of points (`Congruent f`): without function extensionality that is the exact hypothesis.
-- The counting bound of the source (Proposition 1.2) is not claimed.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.CylinderUniversal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs as AP
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as ≡
open import Tensor.Cylinder R
open import Relation.Binary.Reasoning.Setoid setoid

-- Indicator of a decision.
δ : ∀ {A : Set} → Dec A → Carrier
δ (yes _) = 1#
δ (no _) = 0#

sumL-map-cong : ∀ {A : Set} {g g′ : A → Carrier} → (∀ a → g a ≈ g′ a) → ∀ as → sumL (map g as) ≈ sumL (map g′ as)
sumL-map-cong e [] = refl
sumL-map-cong e (a ∷ as) = +-cong (e a) (sumL-map-cong e as)

module _ {A : Set} (_≟_ : (a b : A) → Dec (a ≡ b)) (a : A → Carrier) where

  -- Σ_{v∈vs} [y = v]·a v vanishes when y ∉ vs.
  pick-none : ∀ y vs → All (y ≢_) vs → sumL (map (λ v → δ (y ≟ v) * a v) vs) ≈ 0#
  pick-none y [] _ = refl
  pick-none y (v ∷ vs) (p ∷ ps) with y ≟ v
  ... | yes e = contradiction e p
  ... | no _ = trans (+-cong (zeroˡ _) (pick-none y vs ps)) (+-identityˡ 0#)

  -- Over a duplicate-free list containing y it selects a y.
  pick : ∀ y vs → AllPairs _≢_ vs → y ∈ vs → sumL (map (λ v → δ (y ≟ v) * a v) vs) ≈ a y
  pick y (.y ∷ vs) (u AP.∷ us) (here ≡.refl) with y ≟ y
  ... | yes _ = trans (+-cong (*-identityˡ _) (pick-none y vs u)) (+-identityʳ _)
  ... | no n = contradiction ≡.refl n
  pick y (v ∷ vs) (u AP.∷ us) (there m) with y ≟ v
  ... | yes e = contradiction (≡.sym e) (All.lookup u m)
  ... | no _ = trans (+-cong (zeroˡ _) (pick y vs us m)) (+-identityˡ _)

module _ {t : ℕ} (X : Fin (suc (suc t)) → Set) where

  -- The point with block 1 replaced by v.
  ins : X (fs fz) → Rest X (fs fz) → Pt X
  ins v rest j with j FinP.≟ fs fz
  ... | yes ≡.refl = v
  ... | no p = rest j p

  ins-restrict : ∀ x j → ins (x (fs fz)) (restrict X (fs fz) x) j ≡ x j
  ins-restrict x j with j FinP.≟ fs fz
  ... | yes ≡.refl = ≡.refl
  ... | no p = ≡.refl

  module Universal (vals : List (X (fs fz))) (_≟_ : (a b : X (fs fz)) → Dec (a ≡ b))
    (complete : ∀ y → y ∈ vals) (unique : AllPairs _≢_ vals)
    (f : Pt X → Carrier) (cong-f : ∀ x y → (∀ j → x j ≡ y j) → f x ≈ f y) where

    term : X (fs fz) → Term X
    term v fz rest = δ (rest (fs fz) (λ ()) ≟ v)
    term v (fs fz) rest = f (ins v rest)
    term v (fs (fs _)) rest = 1#

    evalTerm-term : ∀ v x → evalTerm X (term v) x ≈ δ (x (fs fz) ≟ v) * f (ins v (restrict X (fs fz) x))
    evalTerm-term v x = *-cong refl (trans (*-cong refl (prodF-1 t)) (*-identityʳ _))

    soundU : ∀ x → f x ≈ evalSum X (map term vals) x
    soundU x = begin
      f x
        ≈⟨ cong-f x _ (λ j → ≡.sym (ins-restrict x j)) ⟩
      f (ins (x (fs fz)) (restrict X (fs fz) x))
        ≈⟨ sym (pick _≟_ (λ v → f (ins v (restrict X (fs fz) x))) (x (fs fz)) vals unique (complete _)) ⟩
      sumL (map (λ v → δ (x (fs fz) ≟ v) * f (ins v (restrict X (fs fz) x))) vals)
        ≈⟨ sym (sumL-map-cong (λ v → evalTerm-term v x) vals) ⟩
      sumL (map (λ v → evalTerm X (term v) x) vals)
        ≈⟨ reflMap vals ⟩
      evalSum X (map term vals) x ∎
      where
      reflMap : ∀ vs → sumL (map (λ v → evalTerm X (term v) x) vs) ≈ evalSum X (map term vs) x
      reflMap [] = refl
      reflMap (v ∷ vs) = +-cong refl (reflMap vs)

    universal : Cyl X f
    universal = cyl (map term vals) soundU
