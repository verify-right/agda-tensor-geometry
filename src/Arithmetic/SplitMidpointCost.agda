{-# OPTIONS --safe --without-K #-}
-- Combining the four corner costs of one splitting step.
--
-- Setting (Eto, "The Integers We Thought We Knew", arXiv:2612.04265v1,
-- Lemma A.14 with the corner notation of Lemma A.11). Each corner
-- ij ∈ {00, 01, 10, 11} has a computed cost C_ij and a route cost F_ij.
-- The route-shift step (upper or lower route, Lemma A.14(iii)) gives
--   F_ij − D ≤ s_ij,
-- where D = d·L is the base wire cost and s_ij is the route shift
-- b·(L₊ − L) or a·(L₋ − L). The computed cost approximates the route
-- cost up to an absolute error e_ij:
--   C_ij ≤ F_ij + e_ij.
-- The midpoint cost takes the maximum of the four corners and adds one
-- binary penalty κ, shared by all corners.
--
-- Result (`split-midpoint-cost`).
--   (C00 ⊔ C01 ⊔ C10 ⊔ C11) + κ − D
--     ≤ (s00 ⊔ s01 ⊔ s10 ⊔ s11) + (e00 ⊔ e01 ⊔ e10 ⊔ e11) + κ.
-- The error term is kept explicit; dividing by the power (the 1/n
-- normalisation of the source) is left to the caller. Costs live in ℤ;
-- no sign assumptions on s, e or κ are needed. Only monotonicity of
-- `_+_` and the least-upper-bound property of `_⊔_` are used. This is
-- the elementary bookkeeping step of the source, not a new result.
module Arithmetic.SplitMidpointCost where

open import Data.Integer.Base using (ℤ; _+_; _-_; -_; _≤_; _⊔_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; subst₂)

------------------------------------------------------------------------
-- Maximum of four values.

max4 : ℤ → ℤ → ℤ → ℤ → ℤ
max4 w x y z = (w ⊔ x) ⊔ (y ⊔ z)

private
  ≤-trans = ZP.≤-trans

  in-w : ∀ w x y z → w ≤ max4 w x y z
  in-w w x y z = ≤-trans (ZP.i≤i⊔j w x) (ZP.i≤i⊔j (w ⊔ x) (y ⊔ z))

  in-x : ∀ w x y z → x ≤ max4 w x y z
  in-x w x y z = ≤-trans (ZP.i≤j⊔i w x) (ZP.i≤i⊔j (w ⊔ x) (y ⊔ z))

  in-y : ∀ w x y z → y ≤ max4 w x y z
  in-y w x y z = ≤-trans (ZP.i≤i⊔j y z) (ZP.i≤j⊔i (w ⊔ x) (y ⊔ z))

  in-z : ∀ w x y z → z ≤ max4 w x y z
  in-z w x y z = ≤-trans (ZP.i≤j⊔i y z) (ZP.i≤j⊔i (w ⊔ x) (y ⊔ z))

-- Least upper bound for four values.
max4-lub : ∀ {w x y z u} → w ≤ u → x ≤ u → y ≤ u → z ≤ u →
           max4 w x y z ≤ u
max4-lub hw hx hy hz = ZP.⊔-lub (ZP.⊔-lub hw hx) (ZP.⊔-lub hy hz)

------------------------------------------------------------------------
-- One corner: route shift plus absolute error.

private
  -- C ≤ F + e and F − D ≤ s give C ≤ D + (s + e).
  corner-bound : ∀ {C} F D {s} e → C ≤ F + e → F - D ≤ s → C ≤ D + (s + e)
  corner-bound {C} F D {s} e hC hF =
    ≤-trans hC (subst (_≤ D + (s + e)) (eq F D e)
      (ZP.+-monoʳ-≤ D (ZP.+-monoˡ-≤ e hF)))
    where
    eq : ∀ F D e → D + (F - D + e) ≡ F + e
    eq = solve-∀

  -- u ≤ D + M gives u + κ − D ≤ M + κ.
  remove-base : ∀ {u D M} κ → u ≤ D + M → u + κ - D ≤ M + κ
  remove-base {u} {D} {M} κ h =
    subst₂ _≤_ (assoc u κ D) (eq D M κ) (ZP.+-monoˡ-≤ (κ - D) h)
    where
    assoc : ∀ u κ D → u + (κ - D) ≡ u + κ - D
    assoc = solve-∀
    eq : ∀ D M κ → D + M + (κ - D) ≡ M + κ
    eq = solve-∀

------------------------------------------------------------------------
-- Four corners combined by max with one common penalty.

split-midpoint-cost :
  ∀ {C00 C01 C10 C11 F00 F01 F10 F11 s00 s01 s10 s11 e00 e01 e10 e11 D}
  (κ : ℤ) →
  C00 ≤ F00 + e00 → C01 ≤ F01 + e01 → C10 ≤ F10 + e10 → C11 ≤ F11 + e11 →
  F00 - D ≤ s00 → F01 - D ≤ s01 → F10 - D ≤ s10 → F11 - D ≤ s11 →
  max4 C00 C01 C10 C11 + κ - D
    ≤ max4 s00 s01 s10 s11 + max4 e00 e01 e10 e11 + κ
split-midpoint-cost
  {C00} {C01} {C10} {C11} {F00} {F01} {F10} {F11}
  {s00} {s01} {s10} {s11} {e00} {e01} {e10} {e11} {D}
  κ c00 c01 c10 c11 f00 f01 f10 f11 =
  remove-base {max4 C00 C01 C10 C11} {D} {S + E} κ
    (max4-lub (lift (corner-bound F00 D e00 c00 f00) (in-w s00 s01 s10 s11) (in-w e00 e01 e10 e11))
              (lift (corner-bound F01 D e01 c01 f01) (in-x s00 s01 s10 s11) (in-x e00 e01 e10 e11))
              (lift (corner-bound F10 D e10 c10 f10) (in-y s00 s01 s10 s11) (in-y e00 e01 e10 e11))
              (lift (corner-bound F11 D e11 c11 f11) (in-z s00 s01 s10 s11) (in-z e00 e01 e10 e11)))
  where
  S = max4 s00 s01 s10 s11
  E = max4 e00 e01 e10 e11
  lift : ∀ {C s e} → C ≤ D + (s + e) → s ≤ S → e ≤ E → C ≤ D + (S + E)
  lift h hs he = ≤-trans h (ZP.+-monoʳ-≤ D (ZP.+-mono-≤ hs he))
