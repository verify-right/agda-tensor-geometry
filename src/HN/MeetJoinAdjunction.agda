{-# OPTIONS --safe --without-K #-}
-- A concrete adjunction for the defect calculus: the coreflection y ↦ y ∧ b and the reflection y ↦ y ∨ b.
--
-- On a valued lattice with a fixed element b, y ↦ y ∧ b is the coreflection onto the down-set ↓b: it is
-- monotone, lies below the identity and is rank-contracting by the modular law (val(y∧b) − val(x∧b) ≤
-- val y − val x for x ≤ y). Dually y ↦ y ∨ b is the reflection onto ↑b: monotone, above the identity, and
-- rank-contracting because val(y∨b) − val(x∨b) = (val y − val x) − (val(y∧b) − val(x∧b)) and y ↦ val(y∧b)
-- is monotone. These are the round trips F∘G of the adjunctions ↓b ⊣ incl and incl ⊣ ↑b, so they are
-- instances of `HN.AdjunctionDefect.Counit` and `.Unit`:
--     `meet-defect y = val y − val(y∧b)`  = length of y/(y∧b) ≅ (y∨b)/b: budget 1, zero exactly below b;
--     `join-defect y = val(y∨b) − val y`  = length of (y∨b)/y ≅ b/(y∧b): budget 1, zero exactly above b.
-- This supplies the concrete adjunction between cost models that `HN.AdjunctionDefect` abstracts: the cost
-- is rank, the counit defect is the rank that a restriction to ↓b discards.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.MeetJoinAdjunction {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; val-cong)
open import HN.PerturbationBudget L using (module Budget)
import HN.AdjunctionDefect L as AD

module Core (V : Valuation) (b : A) where
  open Valuation V
  open Budget V using (lip-meet)

  ------------------------------------------------------------------
  -- Coreflection y ↦ y ∧ b

  ∧-mono : ∀ {x y} → x ≤ y → x ∧ b ≤ y ∧ b
  ∧-mono x≤y = ∧-greatest (trans (x∧y≤x _ _) x≤y) (x∧y≤y _ _)

  ∧-contract : ∀ {x y} → x ≤ y → + val (y ∧ b) - + val (x ∧ b) ≤ᶻ + val y - + val x
  ∧-contract {x} {y} x≤y = ZP.≤-trans (proj₁ (lip-meet b x≤y)) (ZP.≤-reflexive (ZP.*-identityˡ (+ val y - + val x)))

  module Meet = AD.Counit V (λ y → y ∧ b) ∧-mono (λ y → x∧y≤x y b) ∧-contract

  -- the counit defect vanishes exactly on the reflective part, the elements below b
  meet-defect-zero : ∀ {y} → y ≤ b → Meet.δ y ≡ 0ℤ
  meet-defect-zero {y} y≤b = Meet.δ-zero y (antisym (x∧y≤x y b) (∧-greatest refl y≤b))

  ------------------------------------------------------------------
  -- Reflection y ↦ y ∨ b

  ∨-mono : ∀ {x y} → x ≤ y → x ∨ b ≤ y ∨ b
  ∨-mono x≤y = ∨-least (trans x≤y (x≤x∨y _ _)) (y≤x∨y _ _)

  private
    lift : ∀ m n k l → m +ₙ n ≡ k +ₙ l → + m + + n ≡ + k + + l
    lift m n k l e = PE.trans (PE.sym (ZP.pos-+ m n)) (PE.trans (PE.cong +_ e) (ZP.pos-+ k l))

    rearr : ∀ vy vx jy jx my mx β → jy + my ≡ vy + β → jx + mx ≡ vx + β → (vy - vx) - (jy - jx) ≡ my - mx
    rearr vy vx jy jx my mx β h₁ h₂ = PE.trans (PE.cong₂ (λ s t → (vy - vx) - (s - t)) (isol jy my vy β h₁) (isol jx mx vx β h₂)) (alg vy vx my mx β)
      where
      isol : ∀ j m v β → j + m ≡ v + β → j ≡ (v + β) - m
      isol j m v β h = PE.trans (PE.sym (cancel j m)) (PE.cong (_- m) h)
        where cancel : ∀ j m → (j + m) - m ≡ j
              cancel = solve-∀
      alg : ∀ vy vx my mx β → (vy - vx) - (((vy + β) - my) - ((vx + β) - mx)) ≡ my - mx
      alg = solve-∀

  ∨-contract : ∀ {x y} → x ≤ y → + val (y ∨ b) - + val (x ∨ b) ≤ᶻ + val y - + val x
  ∨-contract {x} {y} x≤y = ZP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (PE.sym eq) nonneg)
    where
    eq : (+ val y - + val x) - (+ val (y ∨ b) - + val (x ∨ b)) ≡ + val (y ∧ b) - + val (x ∧ b)
    eq = rearr (+ val y) (+ val x) (+ val (y ∨ b)) (+ val (x ∨ b)) (+ val (y ∧ b)) (+ val (x ∧ b)) (+ val b)
           (lift (val (y ∨ b)) (val (y ∧ b)) (val y) (val b) (modular y b))
           (lift (val (x ∨ b)) (val (x ∧ b)) (val x) (val b) (modular x b))
    nonneg : 0ℤ ≤ᶻ + val (y ∧ b) - + val (x ∧ b)
    nonneg = ZP.i≤j⇒0≤j-i (Data.Integer.Base.+≤+ (val-mono (∧-mono x≤y)))

  module Join = AD.Unit V (λ y → y ∨ b) ∨-mono (λ y → x≤x∨y y b) ∨-contract

  -- the unit defect vanishes exactly on the reflective part, the elements above b
  join-defect-zero : ∀ {y} → b ≤ y → Join.η y ≡ 0ℤ
  join-defect-zero {y} b≤y = PE.trans (PE.cong (λ t → + t - + val y) (val-cong V (antisym (∨-least refl b≤y) (x≤x∨y y b))))
                                      (ZP.+-inverseʳ (+ val y))
