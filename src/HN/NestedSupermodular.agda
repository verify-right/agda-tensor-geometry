{-# OPTIONS --safe --without-K #-}
-- When is D + w·Δ supermodular? A sufficient condition and a counterexample.
--
-- Δ(S) = val(L′∧S) − val(L∧S) for a nested pair L ≤ L′ (`HN.NestedLength`). Δ is supermodular iff
-- Δ x + Δ y ≤ Δ(x∧y) + Δ(x∨y). Write m_B(x,y) = val(B∧(x∨y)) + val(B∧(x∧y)) − val(B∧x) − val(B∧y) for the
-- modular defect of the map x ↦ val(B∧x). Then Δ's supermodularity defect is m_{L′} − m_L.
--   `meet-distributes⇒modular`  if B∧(x∨y) ≈ (B∧x)∨(B∧y) then m_B(x,y) = 0: val(B∧·) is modular at (x,y),
--                              because (B∧x)∧(B∧y) = B∧(x∧y) and `Valuation.modular` applies.
--   `Δ-modular`                if L and L′ both meet-distribute over the pair (x,y), Δ x + Δ y = Δ(x∧y) + Δ(x∨y).
--   `supermodular-D′`          then D + w·Δ is supermodular for every w whenever D is.
-- In particular this holds on every distributive lattice (divisor lattices, lattices of ideals of a
-- chain-product), and trivially when L = ⊥, where Δ(S) = val(L′∧S) and m_{L′} ≥ 0 is the only term.
-- Counterexample (`Presentation.NestedSupermodularFailure`; also exhaustive in `experiments/nested_defect_supermodularity.py`): in the lattice M₃ of subspaces of F₂²
-- (three lines a, b, c; rank), L = a, L′ = ⊤, x = b, y = c gives Δ x = Δ y = 1, Δ(x∧y) = 0, Δ(x∨y) = 1, so
-- 1 + 1 > 0 + 1 and, with D = 0 and w ≥ 1, D + w·Δ is not supermodular. M₃ is modular, so the failure is not
-- repaired by modularity of the lattice; it is exactly the non-distributivity of the lattice of subgroups
-- of (ℤ/p)². This is the module-theoretic case, so abstract valued-lattice models and actual quotient
-- constructions differ here: `HN.NestedPerturbation` must keep supermodularity as a hypothesis for
-- non-cyclic p-groups.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.NestedSupermodular {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_)
import Data.Nat.Properties
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; val-cong)
import HN.NestedLength L as NL

module Core (V : Valuation) where
  open Valuation V

  meet-meet : ∀ B x y → B ∧ (x ∧ y) ≈ (B ∧ x) ∧ (B ∧ y)
  meet-meet B x y = antisym
    (∧-greatest (∧-greatest (x∧y≤x _ _) (trans (x∧y≤y _ _) (x∧y≤x x y)))
                (∧-greatest (x∧y≤x _ _) (trans (x∧y≤y _ _) (x∧y≤y x y))))
    (∧-greatest (trans (x∧y≤x _ _) (x∧y≤x B x))
                (∧-greatest (trans (x∧y≤x _ _) (x∧y≤y B x)) (trans (x∧y≤y _ _) (x∧y≤y B y))))

  -- B∧(x∨y) ≈ (B∧x)∨(B∧y) makes x ↦ val(B∧x) modular at (x,y).
  meet-distributes⇒modular : ∀ B x y → B ∧ (x ∨ y) ≈ (B ∧ x) ∨ (B ∧ y) →
    val (B ∧ (x ∨ y)) +ₙ val (B ∧ (x ∧ y)) ≡ val (B ∧ x) +ₙ val (B ∧ y)
  meet-distributes⇒modular B x y d =
    PE.trans (PE.cong₂ _+ₙ_ (val-cong V d) (val-cong V (meet-meet B x y))) (modular (B ∧ x) (B ∧ y))

  module _ (Lo Lp : A) (Lo≤Lp : Lo ≤ Lp) where
    open NL.Nested V Lo Lp Lo≤Lp using (Δ)

    lem : ∀ a b c d e f g h → c + d ≡ a + b → g + h ≡ e + f → (a - e) + (b - f) ≡ (c - g) + (d - h)
    lem a b c d e f g h h₁ h₂ =
      PE.trans (s₁ a b e f)
        (PE.trans (PE.cong₂ _-_ (PE.sym h₁) (PE.sym h₂)) (s₂ c d g h))
      where
      s₁ : ∀ a b e f → (a - e) + (b - f) ≡ (a + b) - (e + f)
      s₁ = solve-∀
      s₂ : ∀ c d g h → (c + d) - (g + h) ≡ (c - g) + (d - h)
      s₂ = solve-∀

    -- If both L and L′ meet-distribute over x ∨ y, Δ is modular at (x,y).
    Δ-modular : ∀ x y → Lp ∧ (x ∨ y) ≈ (Lp ∧ x) ∨ (Lp ∧ y) → Lo ∧ (x ∨ y) ≈ (Lo ∧ x) ∨ (Lo ∧ y) →
                Δ x + Δ y ≡ Δ (x ∧ y) + Δ (x ∨ y)
    Δ-modular x y dP dO =
      PE.trans (lem (+ val (Lp ∧ x)) (+ val (Lp ∧ y)) (+ val (Lp ∧ (x ∨ y))) (+ val (Lp ∧ (x ∧ y)))
                    (+ val (Lo ∧ x)) (+ val (Lo ∧ y)) (+ val (Lo ∧ (x ∨ y))) (+ val (Lo ∧ (x ∧ y)))
                    (lift (val (Lp ∧ (x ∨ y))) (val (Lp ∧ (x ∧ y))) (val (Lp ∧ x)) (val (Lp ∧ y)) (meet-distributes⇒modular Lp x y dP))
                    (lift (val (Lo ∧ (x ∨ y))) (val (Lo ∧ (x ∧ y))) (val (Lo ∧ x)) (val (Lo ∧ y)) (meet-distributes⇒modular Lo x y dO)))
               (ZP.+-comm (Δ (x ∨ y)) (Δ (x ∧ y)))
      where
      lift : ∀ a b c d → a +ₙ b ≡ c +ₙ d → + a + + b ≡ + c + + d
      lift a b c d e = PE.trans (PE.sym (ZP.pos-+ a b)) (PE.trans (PE.cong +_ e) (ZP.pos-+ c d))

    -- Hence D + w·Δ is supermodular whenever D is and both L and L′ meet-distribute over every join.
    supermodular-D′ : ∀ (D : A → ℤ) w → (∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) →
      (∀ x y → Lp ∧ (x ∨ y) ≈ (Lp ∧ x) ∨ (Lp ∧ y)) → (∀ x y → Lo ∧ (x ∨ y) ≈ (Lo ∧ x) ∨ (Lo ∧ y)) →
      ∀ x y → (D x + + w * Δ x) + (D y + + w * Δ y) ≤ᶻ (D (x ∧ y) + + w * Δ (x ∧ y)) + (D (x ∨ y) + + w * Δ (x ∨ y))
    supermodular-D′ D w super dP dO x y =
      ZP.≤-trans (ZP.≤-reflexive (split (D x) (D y) (+ w) (Δ x) (Δ y)))
        (ZP.≤-trans (ZP.+-monoˡ-≤ (+ w * (Δ x + Δ y)) (super x y))
          (ZP.≤-reflexive
            (PE.trans (PE.cong (λ t → (D (x ∧ y) + D (x ∨ y)) + + w * t) (Δ-modular x y (dP x y) (dO x y)))
                      (PE.sym (split (D (x ∧ y)) (D (x ∨ y)) (+ w) (Δ (x ∧ y)) (Δ (x ∨ y)))))))
      where
      split : ∀ a b w u v → (a + w * u) + (b + w * v) ≡ (a + b) + w * (u + v)
      split = solve-∀
