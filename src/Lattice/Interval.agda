{-# OPTIONS --safe --without-K #-}
-- The second isomorphism theorem for strictly valued lattices.
--
-- For elements x, y of a lattice with a strict modular valuation, the maps
--     z ↦ z ∨ x   : [x ∧ y, y] → [x, x ∨ y]
--     w ↦ w ∧ y   : [x, x ∨ y] → [x ∧ y, y]
-- are mutually inverse (`up-down`, `down-up`) and preserve relative valuation
-- (`up-gap`): val (z′ ∨ x) + val z = val (z ∨ x) + val z′.
-- Equality is derived from the valuation: a ≤ b with val a = val b forces a ≈ b (`Strict`).
-- No modularity law of the lattice is assumed, so a strict modular valuation forces the
-- lattice to be modular on these intervals.
-- Reference: G. Birkhoff, Lattice Theory, Ch. I §7 (the “diamond isomorphism”); in subgroup
-- form, the second isomorphism theorem B/(A∩B) ≅ (A+B)/A.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Interval {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; _+_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (+-cancelˡ-≡; +-cancelʳ-≡)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_; con)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open PE.≡-Reasoning
open import Lattice.Valued L

-- Balanced arithmetic: three modular identities determine the fourth value.
arith₁ : ∀ P A B Y Q Z X → P + A ≡ B + Y → B + Q ≡ Z + X → P + Q ≡ X + Y → A ≡ Z
arith₁ P A B Y Q Z X h1 h2 h3 = +-cancelˡ-≡ (P + Q) A Z (begin
  (P + Q) + A ≡⟨ solve 3 (λ p q a → (p :+ q) :+ a := q :+ (p :+ a)) PE.refl P Q A ⟩
  Q + (P + A) ≡⟨ PE.cong (Q +_) h1 ⟩
  Q + (B + Y) ≡⟨ solve 3 (λ q b y → q :+ (b :+ y) := (b :+ q) :+ y) PE.refl Q B Y ⟩
  (B + Q) + Y ≡⟨ PE.cong (_+ Y) h2 ⟩
  (Z + X) + Y ≡⟨ solve 3 (λ z x y → (z :+ x) :+ y := z :+ (x :+ y)) PE.refl Z X Y ⟩
  Z + (X + Y) ≡⟨ PE.cong (Z +_) (PE.sym h3) ⟩
  Z + (P + Q) ≡⟨ solve 3 (λ z p q → z :+ (p :+ q) := (p :+ q) :+ z) PE.refl Z P Q ⟩
  (P + Q) + Z ∎)

arith₂ : ∀ P A Q V Y X W → A + Q ≡ V + X → P + V ≡ W + Y → P + Q ≡ X + Y → A ≡ W
arith₂ P A Q V Y X W h1 h2 h3 = +-cancelˡ-≡ (P + Q) A W (begin
  (P + Q) + A ≡⟨ solve 3 (λ p q a → (p :+ q) :+ a := p :+ (a :+ q)) PE.refl P Q A ⟩
  P + (A + Q) ≡⟨ PE.cong (P +_) h1 ⟩
  P + (V + X) ≡⟨ solve 3 (λ p v x → p :+ (v :+ x) := x :+ (p :+ v)) PE.refl P V X ⟩
  X + (P + V) ≡⟨ PE.cong (X +_) h2 ⟩
  X + (W + Y) ≡⟨ solve 3 (λ x w y → x :+ (w :+ y) := w :+ (x :+ y)) PE.refl X W Y ⟩
  W + (X + Y) ≡⟨ PE.cong (W +_) (PE.sym h3) ⟩
  W + (P + Q) ≡⟨ solve 3 (λ w p q → w :+ (p :+ q) := (p :+ q) :+ w) PE.refl W P Q ⟩
  (P + Q) + W ∎)

module _ (V : Valuation) (strict : Strict V) where
  open Valuation V

  up-down : ∀ {x y z} → (x ∧ y) ≤ z → z ≤ y → ((z ∨ x) ∧ y) ≈ z
  up-down {x} {y} {z} xy≤z z≤y = Eq.sym (strict below (PE.sym (arith₁ _ _ _ _ _ _ _ M1 M2 M3)))
    where
    below : z ≤ ((z ∨ x) ∧ y)
    below = ∧-greatest (x≤x∨y z x) z≤y
    z∧x≈ : (z ∧ x) ≈ (x ∧ y)
    z∧x≈ = antisym (∧-greatest (x∧y≤y z x) (trans (x∧y≤x z x) z≤y)) (∧-greatest xy≤z (x∧y≤x x y))
    top≈ : ((z ∨ x) ∨ y) ≈ (x ∨ y)
    top≈ = antisym (∨-least (∨-least (trans z≤y (y≤x∨y x y)) (x≤x∨y x y)) (y≤x∨y x y))
                   (∨-least (trans (y≤x∨y z x) (x≤x∨y (z ∨ x) y)) (y≤x∨y (z ∨ x) y))
    M1 : val (x ∨ y) + val ((z ∨ x) ∧ y) ≡ val (z ∨ x) + val y
    M1 = PE.trans (PE.cong (λ t → t + val ((z ∨ x) ∧ y)) (PE.sym (val-cong V top≈))) (modular (z ∨ x) y)
    M2 : val (z ∨ x) + val (x ∧ y) ≡ val z + val x
    M2 = PE.trans (PE.cong (λ t → val (z ∨ x) + t) (PE.sym (val-cong V z∧x≈))) (modular z x)
    M3 : val (x ∨ y) + val (x ∧ y) ≡ val x + val y
    M3 = modular x y

  down-up : ∀ {x y w} → x ≤ w → w ≤ (x ∨ y) → ((w ∧ y) ∨ x) ≈ w
  down-up {x} {y} {w} x≤w w≤xy = strict above (arith₂ _ _ _ _ _ _ _ N1 N2 M3)
    where
    above : ((w ∧ y) ∨ x) ≤ w
    above = ∨-least (x∧y≤x w y) x≤w
    meet≈ : ((w ∧ y) ∧ x) ≈ (x ∧ y)
    meet≈ = antisym m1 m2
      where
      m1 = ∧-greatest (x∧y≤y _ x) (trans (x∧y≤x _ x) (x∧y≤y w y))
      m2 = ∧-greatest (∧-greatest (trans (x∧y≤x x y) x≤w) (x∧y≤y x y)) (x∧y≤x x y)
    join≈ : (w ∨ y) ≈ (x ∨ y)
    join≈ = antisym (∨-least w≤xy (y≤x∨y x y)) (∨-least (trans x≤w (x≤x∨y w y)) (y≤x∨y w y))
    N1 : val ((w ∧ y) ∨ x) + val (x ∧ y) ≡ val (w ∧ y) + val x
    N1 = PE.trans (PE.cong (λ t → val ((w ∧ y) ∨ x) + t) (PE.sym (val-cong V meet≈))) (modular (w ∧ y) x)
    N2 : val (x ∨ y) + val (w ∧ y) ≡ val w + val y
    N2 = PE.trans (PE.cong (λ t → t + val (w ∧ y)) (PE.sym (val-cong V join≈))) (modular w y)
    M3 : val (x ∨ y) + val (x ∧ y) ≡ val x + val y
    M3 = modular x y

  -- Both maps preserve relative valuation (balanced form, no truncated subtraction).
  up-gap : ∀ {x y z z′} → (x ∧ y) ≤ z → z ≤ y → z ≤ z′ → z′ ≤ y →
           val (z′ ∨ x) + val z ≡ val (z ∨ x) + val z′
  up-gap {x} {y} {z} {z′} xy≤z z≤y z≤z′ z′≤y = +-cancelʳ-≡ (val (x ∧ y)) _ _ (begin
    (val (z′ ∨ x) + val z) + Q ≡⟨ solve 3 (λ b a q → (b :+ a) :+ q := (b :+ q) :+ a) PE.refl (val (z′ ∨ x)) (val z) Q ⟩
    (val (z′ ∨ x) + Q) + val z ≡⟨ PE.cong (_+ val z) (m z′ (trans xy≤z z≤z′) z′≤y) ⟩
    (val z′ + val x) + val z ≡⟨ solve 3 (λ a x b → (a :+ x) :+ b := (b :+ x) :+ a) PE.refl (val z′) (val x) (val z) ⟩
    (val z + val x) + val z′ ≡⟨ PE.cong (_+ val z′) (PE.sym (m z xy≤z z≤y)) ⟩
    (val (z ∨ x) + Q) + val z′ ≡⟨ solve 3 (λ b q a → (b :+ q) :+ a := (b :+ a) :+ q) PE.refl (val (z ∨ x)) Q (val z′) ⟩
    (val (z ∨ x) + val z′) + Q ∎)
    where
    Q = val (x ∧ y)
    -- val (u ∨ x) + val (x ∧ y) = val u + val x whenever x ∧ y ≤ u ≤ y.
    m : ∀ u → (x ∧ y) ≤ u → u ≤ y → val (u ∨ x) + val (x ∧ y) ≡ val u + val x
    m u h u≤y = PE.trans (PE.cong (λ t → val (u ∨ x) + t) (PE.sym (val-cong V u∧x≈))) (modular u x)
      where
      u∧x≈ : (u ∧ x) ≈ (x ∧ y)
      u∧x≈ = antisym (∧-greatest (x∧y≤y u x) (trans (x∧y≤x u x) u≤y)) (∧-greatest h (x∧y≤x x y))
