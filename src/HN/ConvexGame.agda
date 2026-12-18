{-# OPTIONS --safe --without-K #-}
-- Convex payoffs: comparison of A's guarantees across meets and joins (witnessed form).
--
-- A payoff μ on a lattice is convex if μ(x∧y, x) ≤ μ(y, x∨y) whenever x ≰ y. On the interval [lo, hi], A's
-- guarantee `AU lo hi s` is a move y with lo ≤ y < hi such that μ(y, z) ≤ s for every z with y < z ≤ hi.
-- `AU-meet-join`: for convex μ, if ¬ x ≤ w and u ≤ x ∧ w, then  AU w (x∨w) s ⇒ AU u x s :
-- A's value on [u, x] is at most A's value on [w, x ∨ w]. (Chen–Jeannin, `IsConvexOn.A_le_A_sup`;
-- the Lean statement compares infima, this is the same inequality for witnessed guarantees.)
-- Proof: answer the move y of the right interval by x ∧ y; each reply z satisfies
-- μ(x∧y, z) = μ(z∧y, z) ≤ μ(y, z∨y) ≤ s, using z ≰ y and z∨y ≤ x∨w.
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Relation.Binary.Bundles using (TotalOrder)
module HN.ConvexGame {c ℓ₁ ℓ₂ c′ ℓ₁′ ℓ₂′} (L : Lattice c ℓ₁ ℓ₂) (S : TotalOrder c′ ℓ₁′ ℓ₂′)
  (μ : Lattice.Carrier L → Lattice.Carrier L → TotalOrder.Carrier S) where

open Lattice L renaming (Carrier to A)
open TotalOrder S using () renaming (Carrier to V; _≤_ to _≤ˢ_; trans to transˢ; reflexive to reflexiveˢ; _≈_ to _≈ˢ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Level using (_⊔_)

infix 4 _<ᴸ_
_<ᴸ_ : A → A → Set ℓ₂
a <ᴸ b = a ≤ b × ¬ (b ≤ a)

AU : A → A → V → Set (c ⊔ ℓ₂ ⊔ ℓ₂′)
AU lo hi s = Σ A λ y → lo ≤ y × y <ᴸ hi × (∀ z → y <ᴸ z → z ≤ hi → μ y z ≤ˢ s)

Convex : Set (c ⊔ ℓ₂ ⊔ ℓ₂′)
Convex = ∀ x y → ¬ (x ≤ y) → μ (x ∧ y) x ≤ˢ μ y (x ∨ y)

-- μ is insensitive to replacing the left endpoint by an equal element
Cong : Set (c ⊔ ℓ₁ ⊔ ℓ₁′)
Cong = ∀ {a b z} → a ≈ b → μ a z ≈ˢ μ b z

AU-meet-join : Convex → Cong → ∀ {x w u s} → ¬ (x ≤ w) → u ≤ (x ∧ w) → AU w (x ∨ w) s → AU u x s
AU-meet-join cvx cong {x} {w} {u} {s} x≰w u≤xw (y , w≤y , (y≤xw , xw≰y) , all) =
  (x ∧ y) , u≤xy , (x∧y≤x x y , x≰x∧y) , reply
  where
  u≤x = trans u≤xw (x∧y≤x x w)
  u≤xy : u ≤ (x ∧ y)
  u≤xy = ∧-greatest u≤x (trans (trans u≤xw (x∧y≤y x w)) w≤y)
  x≰x∧y : ¬ (x ≤ (x ∧ y))
  x≰x∧y x≤xy = xw≰y (∨-least (trans x≤xy (x∧y≤y x y)) w≤y)
  reply : ∀ z → (x ∧ y) <ᴸ z → z ≤ x → μ (x ∧ y) z ≤ˢ s
  reply z (xy≤z , z≰xy) z≤x = transˢ (reflexiveˢ (cong (Eq.sym eq))) (transˢ (cvx z y z≰y) step)
    where
    z≰y : ¬ (z ≤ y)
    z≰y z≤y = z≰xy (∧-greatest z≤x z≤y)
    eq : (z ∧ y) ≈ (x ∧ y)
    eq = antisym (∧-greatest (trans (x∧y≤x z y) z≤x) (x∧y≤y z y)) (∧-greatest xy≤z (x∧y≤y x y))
    y≤zy : y ≤ (z ∨ y)
    y≤zy = y≤x∨y z y
    zy≰y : ¬ ((z ∨ y) ≤ y)
    zy≰y h = z≰y (trans (x≤x∨y z y) h)
    zy≤xw : (z ∨ y) ≤ (x ∨ w)
    zy≤xw = ∨-least (trans z≤x (x≤x∨y x w)) y≤xw
    step : μ y (z ∨ y) ≤ˢ s
    step = all (z ∨ y) (y≤zy , zy≰y) zy≤xw
