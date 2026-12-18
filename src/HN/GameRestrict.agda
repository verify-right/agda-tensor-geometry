{-# OPTIONS --safe --without-K #-}
-- Restriction of a Harder–Narasimhan game to an interval [lo, hi], and semistability.
--
-- The restricted game has points z with lo ≤ z ≤ hi, bottom lo, top hi and payoff inherited from μ.
-- A game is *semistable at v* if on every bottom-anchored interval [⊥, y] (⊥ < y) player A has a move
-- guaranteeing payoff ≤ v (`AU` of the restriction): no subinterval has a larger A-value than v.
-- Results:
--   `semistable⇒AU`  semistability at v gives A's guarantee `AU v` for the whole game (y = ⊤ restricts to the game);
--   `semistable⇒BU`  and B's ceiling `BU v`: for every y > ⊥ some u < y has μ u y ≤ v.
-- Hence a semistable game at v with B's floor `BL v` has both players' guarantees equal to v.
-- Source: Chen & Jeannin, *Harder–Narasimhan Games*, `PayoffFunction/Restrict.lean` and
-- `IsSemistable.B_top_le_A_top` (`NashEquilibrium.lean`); constructive counterpart with witnessed moves.
--   `Nash v` (A has `AU v`, every B-guarantee is ≤ v) ⇔ semistability at v: `semistable⇒Nash`, and
--   `Nash⇒semistable` given a first-mover value on each bottom-anchored restriction.
module HN.GameRestrict where

open import Level using (Level)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (TotalOrder)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
import HN.Game as G

module Restrict {c ℓ₁ ℓ₂} (S : TotalOrder c ℓ₁ ℓ₂) {X : Set} (_<_ : Rel X Level.zero)
         (μ : X → X → TotalOrder.Carrier S) (lo hi : X) (lo<hi : lo < hi) where

  _≤ˣ_ : Rel X Level.zero
  a ≤ˣ b = a < b ⊎ a ≡ b

  Xʳ : Set
  Xʳ = Σ X λ z → lo ≤ˣ z × z ≤ˣ hi

  _<ʳ_ : Rel Xʳ Level.zero
  a <ʳ b = proj₁ a < proj₁ b

  ⊥ʳ ⊤ʳ : Xʳ
  ⊥ʳ = lo , inj₂ PE.refl , inj₁ lo<hi
  ⊤ʳ = hi , inj₁ lo<hi , inj₂ PE.refl

  μʳ : Xʳ → Xʳ → TotalOrder.Carrier S
  μʳ a b = μ (proj₁ a) (proj₁ b)

  module Restricted = G.Payoff S _<ʳ_ ⊤ʳ ⊥ʳ μʳ

module Semistable {c ℓ₁ ℓ₂} (S : TotalOrder c ℓ₁ ℓ₂) {X : Set} (_<_ : Rel X Level.zero) (⊤ ⊥ : X)
         (μ : X → X → TotalOrder.Carrier S) where
  open TotalOrder S renaming (Carrier to V)
  module Whole = G.Payoff S _<_ ⊤ ⊥ μ

  SemistableAt : V → Set _
  SemistableAt v = ∀ y (p : ⊥ < y) → Restrict.Restricted.AU S _<_ μ ⊥ y p v

  -- B's ceiling: every y > ⊥ has a point u < y with μ u y ≤ v
  semistable⇒BU : ∀ {v} → SemistableAt v → Whole.BU v
  semistable⇒BU ss y ⊥<y with ss y ⊥<y
  ... | (u , _) , u<y , all = u , u<y , all (Restrict.⊤ʳ S _<_ μ ⊥ y ⊥<y) u<y

  -- A's guarantee for the whole game, via y = ⊤ (needs transitivity and ⊤ as the top element)
  semistable⇒AU : (∀ {a b d} → a < b → b < d → a < d) → (∀ u → u < ⊤ ⊎ u ≡ ⊤) → ∀ {v} → (⊥ < ⊤) → SemistableAt v → Whole.AU v
  semistable⇒AU <-trans top ⊥<⊤ ss with ss ⊤ ⊥<⊤
  ... | (x , lox , _) , x<⊤ , all = x , x<⊤ , λ u x<u → all (u , lo≤u x u lox x<u , top u) x<u
    where lo≤u : ∀ x u → (⊥ < x ⊎ ⊥ ≡ x) → x < u → (⊥ < u ⊎ ⊥ ≡ u)
          lo≤u x u (inj₁ l<x) x<u = inj₁ (<-trans l<x x<u)
          lo≤u x u (inj₂ PE.refl) x<u = inj₁ x<u

  ------------------------------------------------------------------
  -- Equilibrium ⇔ semistability (witnessed form).
  -- `Nash v`: A has an `AU v` move and every B-guarantee is ≤ v (A's value is v and B's value is ≤ v).

  Nash : V → Set _
  Nash v = Whole.AU v × (∀ {s} → Whole.BL s → s ≤ v)

  semistable⇒Nash : (∀ {a b d} → a < b → b < d → a < d) → (∀ u → u < ⊤ ⊎ u ≡ ⊤) → ∀ {v} → ⊥ < ⊤ → SemistableAt v → Nash v
  semistable⇒Nash <-trans top ⊥<⊤ ss = semistable⇒AU <-trans top ⊥<⊤ ss , λ bl → Whole.BL-BU bl (semistable⇒BU ss)

  -- Converse, given a first-mover value on each bottom-anchored restriction (e.g. from `HN.Game.first-mover`)
  -- and ⊥ below every point.
  Nash⇒semistable : (∀ {a b d} → a < b → b < d → a < d) → (∀ u → ⊥ < u ⊎ ⊥ ≡ u) →
                    (∀ y (p : ⊥ < y) → Σ V λ m → Restrict.Restricted.AU S _<_ μ ⊥ y p m × Restrict.Restricted.BL S _<_ μ ⊥ y p m) →
                    ∀ {v} → Nash v → SemistableAt v
  Nash⇒semistable <-trans bot rfm (_ , bound) y p with rfm y p
  ... | m , (x , x<⊤ , all) , ((w , lw , wy) , ⊥<w , bl) = x , x<⊤ , λ u x<u → trans (all u x<u) m≤v
    where
    m≤v : _
    m≤v = bound (w , ⊥<w , λ u u<w → bl (u , bot u , up u w u<w wy) u<w)
      where up : ∀ u w → u < w → (w < y ⊎ w ≡ y) → (u < y ⊎ u ≡ y)
            up u w u<w (inj₁ w<y) = inj₁ (<-trans u<w w<y)
            up u w u<w (inj₂ PE.refl) = inj₁ u<w
