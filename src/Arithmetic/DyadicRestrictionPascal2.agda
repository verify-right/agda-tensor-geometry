{-# OPTIONS --safe --without-K #-}
-- Pascal regrouping, part 2: the sum of a Pascal row is the next word-tree stage.
--   Gₙ₊₁ = ⊕ⱼ Gₙ₊₁,ⱼ  ≈  X ⊗ Gₙ ⊕ X′ ⊗ Gₙ.
-- The interleaving X′t₀ ⊕ (Xt₀ ⊕ X′t₁) ⊕ … is not permuted n-arily.  Induction on the row uses
-- only associativity, commutativity and ⊗-distributivity of one pair of stages per step.
module Arithmetic.DyadicRestrictionPascal2 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionAssoc using (SelRestricts-assoc)
open import Arithmetic.DyadicRestrictionDirectLemmas
  using (SelRestricts-direct-comm; SelRestricts-assoc-rev; SelRestricts-kron-direct-right; SelRestricts-direct-kron-right)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg; shG; shH; zG; zH; zS; shK′)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage; stepStage; SelRestricts-kron-right)
open Stage
open import Arithmetic.DyadicRestrictionPascal
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (kron; direct)

------------------------------------------------------------------------
-- Stages up to two-way selection restriction.

infix 4 _≈ₛ_
record _≈ₛ_ {ds es} (A B : Stage ds es) : Set where
  constructor _,,_
  field
    fwd : SelRestricts (tens A) (tens B)
    bwd : SelRestricts (tens B) (tens A)
open _≈ₛ_

-- A record, not a product: its parameters are then recovered from its type.

≈ₛ-refl : ∀ {ds es} (A : Stage ds es) → A ≈ₛ A
≈ₛ-refl A = SelRestricts-refl _ ,, SelRestricts-refl _

≈ₛ-sym : ∀ {ds es} {A B : Stage ds es} → A ≈ₛ B → B ≈ₛ A
≈ₛ-sym (f ,, g) = g ,, f

≈ₛ-trans : ∀ {ds es} {A B C : Stage ds es} → A ≈ₛ B → B ≈ₛ C → A ≈ₛ C
≈ₛ-trans (f ,, g) (f′ ,, g′) = SelRestricts-trans f f′ ,, SelRestricts-trans g′ g

⊕ₛ-cong : ∀ {ds es} {A A′ B B′ : Stage ds es} → A ≈ₛ A′ → B ≈ₛ B′ → A ⊕ₛ B ≈ₛ A′ ⊕ₛ B′
⊕ₛ-cong {A = stage _ D _} {stage _ D′ _} {stage _ E _} {stage _ E′ _} (f ,, g) (f′ ,, g′) =
  SelRestricts-direct (zSum D E) (zSum D′ E′) f f′ ,, SelRestricts-direct (zSum D′ E′) (zSum D E) g g′

⊕ₛ-comm : ∀ {ds es} (A B : Stage ds es) → A ⊕ₛ B ≈ₛ B ⊕ₛ A
⊕ₛ-comm (stage _ D S) (stage _ E T) =
  SelRestricts-direct-comm (zSum D E) (zSum E D) S T ,, SelRestricts-direct-comm (zSum E D) (zSum D E) T S

⊕ₛ-assoc : ∀ {ds es} (A B C : Stage ds es) → (A ⊕ₛ B) ⊕ₛ C ≈ₛ A ⊕ₛ (B ⊕ₛ C)
⊕ₛ-assoc (stage _ D S) (stage _ E T) (stage _ F U) =
  SelRestricts-assoc-rev (zSum D E) (zSum (sD D E) F) (zSum E F) (zSum D (sD E F)) S T U ,,
  SelRestricts-assoc (zSum D E) (zSum (sD D E) F) (zSum E F) (zSum D (sD E F)) S T U

-- a ⊕ (b ⊕ (c ⊕ d)) ≈ (a ⊕ c) ⊕ (b ⊕ d)
shuffle : ∀ {ds es} (a b c d : Stage ds es) → a ⊕ₛ (b ⊕ₛ (c ⊕ₛ d)) ≈ₛ (a ⊕ₛ c) ⊕ₛ (b ⊕ₛ d)
shuffle a b c d = ≈ₛ-trans {B = a ⊕ₛ (c ⊕ₛ (b ⊕ₛ d))} inner (≈ₛ-sym (⊕ₛ-assoc a c (b ⊕ₛ d)))
  where
  mid : b ⊕ₛ (c ⊕ₛ d) ≈ₛ c ⊕ₛ (b ⊕ₛ d)
  mid = ≈ₛ-trans {B = (b ⊕ₛ c) ⊕ₛ d} (≈ₛ-sym (⊕ₛ-assoc b c d))
        (≈ₛ-trans {B = (c ⊕ₛ b) ⊕ₛ d} (⊕ₛ-cong (⊕ₛ-comm b c) (≈ₛ-refl d)) (⊕ₛ-assoc c b d))
  inner : a ⊕ₛ (b ⊕ₛ (c ⊕ₛ d)) ≈ₛ a ⊕ₛ (c ⊕ₛ (b ⊕ₛ d))
  inner = ⊕ₛ-cong (≈ₛ-refl a) mid
