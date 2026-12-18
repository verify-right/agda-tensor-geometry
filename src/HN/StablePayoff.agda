{-# OPTIONS --safe --without-K #-}
-- Semistable payoffs in a partially ordered monoid: the order-free core of the Jordan–Hölder setting.
--
-- `HN.JordanHolderPayoff` needs a strict valuation and a decidable lattice order to prove that
-- Jordan–Hölder filtrations have equal length. The structure the length proof rests on is collected here
-- for a payoff E : A → G, supermodular and ≤ ε (semistable), with values in any partially ordered monoid
-- (`Algebra.PoMonoid`) — ℤ, ℤ², a lexicographic group; the order of G need not be total or decidable:
--   `Z-∨∧`        the elements of payoff ε are closed under join and meet, so two competing filtrations of
--                 the total slope generate a common refinement inside Z. Only supermodularity and
--                 semistability are used: no valuation, no decidability, no total order, no inverses.
--   `step-equal`  every element of a chain in Z has the same payoff: successive stable factors all carry
--                 the total slope.
-- Restriction to an interval and the gap at an unstable point need subtraction and are in
-- `HN.StableInterval`. What does need extra hypotheses is the length theorem itself, on the lattice side:
-- its diamond and extension lemmas decide whether two covers are comparable (`dec`) and measure a chain by
-- a strict valuation. Nothing about G beyond `PoMonoid` is needed there either.
-- Source: Chen–Jeannin, Harder–Narasimhan games, `JordanHolder/Defs.lean`; the separation of hypotheses
-- is ours.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.StablePayoff {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (Level)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.PoMonoid using (PoMonoid)

module Core {g ℓ} (G : PoMonoid g ℓ) (let open PoMonoid G using (Carrier; _+_; ε; both-zero; identityˡ) renaming (_≤_ to _≤ᴳ_))
            (E : A → Carrier) (E-super : ∀ x y → E x + E y ≤ᴳ E (x ∨ y) + E (x ∧ y))
            (semistable : ∀ x → E x ≤ᴳ ε) where

  Zero : A → Set g
  Zero x = E x ≡ ε

  -- Joins and meets of competing filtrations of the total slope stay at the total slope.
  Z-∨∧ : ∀ {x y} → Zero x → Zero y → Zero (x ∨ y) × Zero (x ∧ y)
  Z-∨∧ {x} {y} zx zy = both-zero (semistable _) (semistable _) (PE.subst (_≤ᴳ E (x ∨ y) + E (x ∧ y)) zero-sum (E-super x y))
    where
    zero-sum : E x + E y ≡ ε
    zero-sum = PE.trans (PE.cong (_+ E y) zx) (PE.trans (identityˡ (E y)) zy)

  -- Successive stable factors of a chain in Z all carry the total slope.
  step-equal : ∀ {x y} → Zero x → Zero y → E x ≡ E y
  step-equal zx zy = PE.trans zx (PE.sym zy)
