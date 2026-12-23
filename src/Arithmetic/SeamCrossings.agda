{-# OPTIONS --safe --without-K #-}
-- Crossing sites of a cut line with two edges of a polygon.
--
-- Eto, The Integers We Thought We Knew, Theorem A.6(c) and Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- A line ⟨u,p⟩ = c crosses an edge [a,b] with f a > 0 > f b, where
-- f p = ⟨u,p⟩ − c, at the rational point Arithmetic.CutIntersection.Cut.cut,
-- the blend of a and b with weights −f b and f a. This module adds
--
--   `crossing`       f x = 0 and x ∈ conv {a,b} for that point x;
--   `seam-sites`     the crossings x₁, x₂ appended to a site vector pts form the
--                    new sites, whose mask C satisfies ClipSideHulls.MaskSites;
--                    ClipSideHulls.mask→seam then gives SeamSites.
module Arithmetic.SeamCrossings where

open import Arithmetic.ClipSideHulls using (MaskSites)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; Split)
open import Arithmetic.CutIntersection using (module Cut)
open import Arithmetic.CutSeamSites using (Located; located-seam; located-seam⁻¹; seam-mask)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.ProjectionChain using (dot) renaming (Vec to Dir)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; _∈_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_; _+_; _*_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open Calc QPlane using (Conv; gen; conv-mix)

-- The affine form ⟨u,p⟩ − c.
form : Dir → ℚ → AffineForm
form (u₁ , u₂) c = affine u₁ u₂ (- c)

eval⇒dot : ∀ u c p → AffineForm.eval (form u c) p ≡ 0ℚ → dot u p ≡ c
eval⇒dot (u₁ , u₂) c (x , y) h =
  trans (sym (go (u₁ * x + u₂ * y) c)) (trans (cong (_+ c) h) (Q.+-identityˡ c))
  where
  go : ∀ a c → (a + - c) + c ≡ a
  go = solve-∀

-- The crossing of [a,b] with the line, on the line and in the segment.
record Crossing (u : Dir) (c : ℚ) (a b : Point) : Set where
  field
    point   : Point
    on-line : dot u point ≡ c
    in-edge : Conv (λ y → y ≡ a ⊎ y ≡ b) point

crossing : ∀ u c {a b} → 0ℚ < AffineForm.eval (form u c) a → AffineForm.eval (form u c) b < 0ℚ →
  Crossing u c a b
crossing u c {a} {b} fa fb = record
  { point = K.cut
  ; on-line = eval⇒dot u c K.cut K.on-line
  ; in-edge = conv-mix S.u S.v S.left⁺ S.right⁺ S.unit (gen (inj₁ refl)) (gen (inj₂ refl)) }
  where
  module K = Cut (form u c) fa fb
  module S = Split K.s

-- The same crossing for an edge entering the positive side.
crossing′ : ∀ u c {a b} → AffineForm.eval (form u c) a < 0ℚ → 0ℚ < AffineForm.eval (form u c) b →
  Crossing u c a b
crossing′ u c {a} {b} fa fb = record
  { point = Crossing.point r
  ; on-line = Crossing.on-line r
  ; in-edge = swap (Crossing.in-edge r) }
  where
  r = crossing u c fb fa
  swap : ∀ {x} → Conv (λ y → y ≡ b ⊎ y ≡ a) x → Conv (λ y → y ≡ a ⊎ y ≡ b) x
  swap = Calc.conv-mono QPlane (λ { (inj₁ e) → inj₂ e ; (inj₂ e) → inj₁ e })
