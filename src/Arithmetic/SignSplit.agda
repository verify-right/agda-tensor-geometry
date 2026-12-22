{-# OPTIONS --safe --without-K #-}
-- A rational sequence in which no negative entry precedes a positive entry
-- is a nonnegative block followed by a nonpositive block.
--
-- `NoRise` relates x to a later y unless x < 0 < y. Theorem `split-noRise`:
-- if every ordered pair of a list satisfies `NoRise`, the list is A ++ B
-- with A nonnegative and B nonpositive. Dually, `NoFall` forbids
-- 0 < x and y < 0 for x before y, and `split-noFall` gives a nonpositive
-- block followed by a nonnegative block.
--
-- Proof by induction on the list. If the head is nonnegative, cons it onto
-- the first block of the tail. If it is negative, the pairs with the head
-- show that every later entry is nonpositive, so the list is one block B.
module Arithmetic.SignSplit where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; map)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable using (yes; no)

NoRise NoFall : ℚ → ℚ → Set
NoRise x y = ¬ (x < 0ℚ × 0ℚ < y)
NoFall x y = ¬ (0ℚ < x × y < 0ℚ)

Split⁺⁻ Split⁻⁺ : List ℚ → Set
Split⁺⁻ as = ∃ λ A → ∃ λ B → as ≡ A ++ B × All (0ℚ ≤_) A × All (_≤ 0ℚ) B
Split⁻⁺ as = ∃ λ A → ∃ λ B → as ≡ A ++ B × All (_≤ 0ℚ) A × All (0ℚ ≤_) B

private
  sign : ∀ x → 0ℚ ≤ x ⊎ x < 0ℚ
  sign x with 0ℚ Q.≤? x
  ... | yes h  = inj₁ h
  ... | no  h  = inj₂ (Q.≰⇒> h)

  sign′ : ∀ x → x ≤ 0ℚ ⊎ 0ℚ < x
  sign′ x with x Q.≤? 0ℚ
  ... | yes h  = inj₁ h
  ... | no  h  = inj₂ (Q.≰⇒> h)

  -- All later entries of a negative head are nonpositive.
  after-neg : ∀ {x as} → x < 0ℚ → All (NoRise x) as → All (_≤ 0ℚ) as
  after-neg x<0 []         = []
  after-neg x<0 (h ∷ hs)   = Q.≮⇒≥ (λ 0<y → h (x<0 , 0<y)) ∷ after-neg x<0 hs

  after-pos : ∀ {x as} → 0ℚ < x → All (NoFall x) as → All (0ℚ ≤_) as
  after-pos 0<x []         = []
  after-pos 0<x (h ∷ hs)   = Q.≮⇒≥ (λ y<0 → h (0<x , y<0)) ∷ after-pos 0<x hs

split-noRise : ∀ {as} → AllPairs NoRise as → Split⁺⁻ as
split-noRise []             = [] , [] , refl , [] , []
split-noRise {x ∷ xs} (h ∷ hs) with sign x
... | inj₁ 0≤x with split-noRise hs
...   | A , B , eq , hA , hB = x ∷ A , B , cong (x ∷_) eq , 0≤x ∷ hA , hB
split-noRise {x ∷ xs} (h ∷ hs) | inj₂ x<0 =
  [] , x ∷ xs , refl , [] , Q.<⇒≤ x<0 ∷ after-neg x<0 h

split-noFall : ∀ {as} → AllPairs NoFall as → Split⁻⁺ as
split-noFall []             = [] , [] , refl , [] , []
split-noFall {x ∷ xs} (h ∷ hs) with sign′ x
... | inj₁ x≤0 with split-noFall hs
...   | A , B , eq , hA , hB = x ∷ A , B , cong (x ∷_) eq , x≤0 ∷ hA , hB
split-noFall {x ∷ xs} (h ∷ hs) | inj₂ 0<x =
  [] , x ∷ xs , refl , [] , Q.<⇒≤ 0<x ∷ after-pos 0<x h
