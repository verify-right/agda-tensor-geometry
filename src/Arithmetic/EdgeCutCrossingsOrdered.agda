{-# OPTIONS --safe --without-K #-}
-- The crossings of the line of (p, q) with conv Z, ordered as the crossings of the cut X of the
-- polygon of Z ∪ C in the direction −edgeN p q (Arithmetic.CutCrossingsOrdered).
--
-- `Setup` fixes the data of Arithmetic.CutDataCrossings for u = −edgeN p q, c = −edgeK p q, where
-- orient p q x = ⟨u,x⟩ − c (Arithmetic.EdgeCutSign.eval-orient). The point b of Z with orient < 0
-- lies below the line and a (orient > 0) above it.
--
-- `crossings-ordered p q Z …` is a `Crossings p q Z` with x₁ = x₁ X and x₂ = x₂ X. The chord of
-- the cut X is then x₂ − x₁ (CutDataCrossings.chord-diff), which is the chord of the node of the
-- edge cut (Arithmetic.EdgeCutCut). Both crossings pairs are those of conv Z ∩ line, so the
-- result agrees with Arithmetic.EdgeCutCrossings.crossings-of-polygon up to the order.
module Arithmetic.EdgeCutCrossingsOrdered where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CutDataCrossings as CDC
import Arithmetic.CutCrossingsOrdered as CCO
open import Arithmetic.EdgeCutGeometry using (Crossings)
open import Arithmetic.SegmentEndpoints using (Seg)
open import Arithmetic.EdgeCutHalf using (crossings-of-LH)
open import Arithmetic.EdgeCutLine
open import Arithmetic.EdgeCutSign using (negN; negK; eval-orient)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.SeamCrossings using (form)
open import Data.Empty using (⊥)
open import Data.Fin.Subset using (⊤; Nonempty)
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; length; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (0ℚ; _<_; _-_)
import Data.Rational.Properties as Q
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module Setup (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) where

  pts = V.fromList Z
  u = negN p q
  c = negK p q
  ia = index Z a∈
  ib = index Z b∈
  ne : Nonempty {length Z} ⊤
  ne = proj₁ ia , ∈⊤

  -- orient p q x = ⟨u,x⟩ − c.
  side : ∀ x → orient p q x ≡ dot u x - c
  side x = sym (eval-orient p q x)

  below : dot u (V.lookup pts (proj₁ ib)) < c
  below = gt-sub (subst (_< 0ℚ) (trans (cong (orient p q) (sym (proj₂ ib))) (side _)) b⁻)

  above : c < dot u (V.lookup pts (proj₁ ia))
  above = lt-sub (subst (0ℚ <_) (trans (cong (orient p q) (sym (proj₂ ia))) (side _)) a⁺)

  on : ∀ {x} → dot u x ≡ c → orient p q x ≡ 0ℚ
  on l = trans (side _) (trans (cong (_- c) l) (Q.+-inverseʳ c))

  off : ∀ {x} → orient p q x ≡ 0ℚ → dot u x ≡ c
  off l = sym (dot-on-line (trans (sym (side _)) l))

  module CO = CCO pts u c ⊤ ne {proj₁ ib} {proj₁ ia} ∈⊤ ∈⊤ below above

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    module S = Setup p q Z a∈ a⁺ b∈ b⁻
    open S using (pts; u; c; side; on; off)
    open S.CO using (x₁X; x₂X; x₁X-line; x₂X-line; x₁X-conv; x₂X-conv; LH-X)

    chord : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → Seg x₁X x₂X x
    chord h l = LH-X (hull-sites Z h) (off l)

    open Chord p q Z x₁X x₂X chord using (LH; distinct)

  abstract
    crossings-ordered : Crossings p q Z
    crossings-ordered = crossings-of-LH p q Z x₁X x₂X (on x₁X-line) (on x₂X-line)
      (in-Z Z x₁X-conv) (in-Z Z x₂X-conv) (distinct ip iq p≢q) LH

    -- The ordered crossings are those of the cut X.
    ordered-x₁ : Crossings.x₁ crossings-ordered ≡ x₁X
    ordered-x₁ = refl

    ordered-x₂ : Crossings.x₂ crossings-ordered ≡ x₂X
    ordered-x₂ = refl

    -- The points of conv Z on the line lie in conv E.
    ordered-LH : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ →
      InHull (Crossings.x₁ crossings-ordered ∷ Crossings.x₂ crossings-ordered ∷ []) x
    ordered-LH = LH
