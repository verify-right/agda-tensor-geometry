{-# OPTIONS --safe --without-K #-}
-- One cutting step over ℚ: e(Z⁺) + e(Z⁻) ≤ e(Z).
--
-- Eto, The Integers We Thought We Knew, Lemma A.8 (Cutting):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Constructive counterpart for a finite site universe, with the price
-- geometry of Arithmetic.PathHull over (ℚ, +, 0, ≤). The excess is
-- e X = w X − δ X, so w X = e X + δ X as in Arithmetic.CutExcess.
--
-- Assembled from
--   Arithmetic.HullCutPrice          δ (Z ∪ C) = δ Z        (hull invariance)
--   Arithmetic.CutIntersectionPrice  δ K = d p q            (seam label price)
--   Arithmetic.CutExcess             the numerical step
-- with Intersecting applied to the two closed sides; their intersection
-- is K and their union is Z ∪ C (Arithmetic.CutMasks).
--
-- Hypotheses that remain arguments:
--   cert    every added site is in the hull of Z (see CutSiteHullPrice);
--   line    every site of K lies between the seam endpoints p and q;
--   widths  w Z⁺ + w Z⁻ = w (Z ∪ C) + w K   (Theorem A.6(c), additivity)
--   hull-w  w (Z ∪ C) = w Z                   (width ignores hull points)
--   flat-w  w K = d p q                       (the width of a collinear set
--                                              is its endpoint distance)
-- K nonempty is given by the endpoint p ∈ K. The agreement of d with the
-- Euclidean length is not used.
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutStep {n : ℕ} where

open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.HullCutPrice {n} using (module Price)
import Arithmetic.CutIntersectionPrice {n} as Seam
import Arithmetic.CutExcess as Excess
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  M = Q.+-0-commutativeMonoid
  Mask = Subset n
  Site = Fin n

  cancelʳ : ∀ {x y k} → x + k ≤ y + k → x ≤ y
  cancelʳ {x} {y} {k} h =
    subst₂≤ (back x k) (back y k) (Q.+-monoˡ-≤ (- k) h)
    where
    back : ∀ x k → (x + k) + - k ≡ x
    back = solve-∀
    subst₂≤ : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a ≤ b → a′ ≤ b′
    subst₂≤ refl refl h = h

  split-excess : ∀ w δ → w ≡ (w - δ) + δ
  split-excess = solve-∀

module Setting
  (δ : Mask → ℚ)
  (sub : Prices.Intersecting M _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0ℚ)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel M _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ)
  (w : Mask → ℚ) where

  open Price M _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ sub point grows cancel
    Q.≤-antisym public using (d; Between; Hull)
  private
    module S = Seam.Price M _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ sub point
      grows cancel Q.≤-antisym

  e : Mask → ℚ
  e X = w X - δ X

  module Step (ss : Vec Sign n) (Z C : Mask) (ne : Nonempty Z)
    (cert : ∀ {z} → z ∈ C → Hull Z z)
    (p q : Site) (pk : p ∈ meet ss Z C) (qk : q ∈ meet ss Z C)
    (line : ∀ {z} → z ∈ meet ss Z C → Between p z q)
    (widths : w (closedSide⁺ ss Z C) + w (closedSide⁻ ss Z C)
            ≡ w (Z ∪ C) + w (meet ss Z C))
    (hull-w : w (Z ∪ C) ≡ w Z)
    (flat-w : w (meet ss Z C) ≡ d p q) where

    private
      Z⁺ = closedSide⁺ ss Z C
      Z⁻ = closedSide⁻ ss Z C
      K = meet ss Z C
      module H = Price.Cut M _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ sub
        point grows cancel Q.≤-antisym ss Z C ne cert
      module Sm = S.Seam K p q pk qk line

    -- δ K = w K.
    flat : δ K ≡ w K
    flat = trans Sm.label-price (sym flat-w)

    -- Lemma A.8.
    cutting : (e Z⁺ + e Z⁻) ≤ e Z
    cutting = Excess.cut-excess _+_ _≤_ Q.≤-refl Q.≤-trans
      (λ {x} → Q.+-monoʳ-≤ x) Q.+-comm Q.+-assoc cancelʳ
      ss Z C w δ (p , pk) (e Z⁺) (e Z⁻) (e Z)
      widths (split-excess _ _) (split-excess _ _)
      (trans hull-w (split-excess _ _))
      (sub Z⁺ Z⁻ (p , pk)) H.hull-price flat
