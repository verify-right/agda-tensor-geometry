{-# OPTIONS --safe --without-K #-}
-- Regression for `Arithmetic.OperatorHeight`: scalar maps x ↦ k·x on ℚ-free data are modelled by their heights
-- directly. Maps: `neg` of height −2 (a contraction), `big` of height 3, and `zero` of height −∞.
-- Composition adds finite heights: the model is (A = Ext, _∘_ = _+ₑ_, h = id), where subadditivity is equality.
module Arithmetic.OperatorHeightExample where

open import Data.Maybe.Base using (just; nothing)
open import Data.Integer.Base using (+_; -[1+_]; _+_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.OperatorHeight

neg big zero′ : Ext
neg = just -[1+ 1 ]      -- −2
big = just (+ 3)
zero′ = -∞

sub : Subadditive _+ₑ_ (λ x → x)
sub g f = ≤ₑ-refl

-- Negative height: contraction, and composites of contractions are contractions.
neg-contraction : Contraction _+ₑ_ (λ x → x) neg
neg-contraction = fin (Data.Integer.Base.-≤+ )
  where open import Data.Integer.Base using (-≤+)

neg∘neg : Contraction _+ₑ_ (λ x → x) (neg +ₑ neg)
neg∘neg = contraction-∘ _+ₑ_ (λ x → x) sub neg-contraction neg-contraction

-- Signed correction: heights −2 and 3 composing to 0 < 1 = −2 + 3 have correction 1; exact case has 0.
corr1 : correction (+ 0) -[1+ 1 ] (+ 3) ≡ 1
corr1 = refl

corr0 : correction (+ 1) -[1+ 1 ] (+ 3) ≡ 0
corr0 = refl

-- Zero map absorbs.
zero-absorbs : (neg +ₑ zero′) ≡ -∞
zero-absorbs = refl
zero-absorbs′ : (zero′ +ₑ big) ≡ -∞
zero-absorbs′ = refl
