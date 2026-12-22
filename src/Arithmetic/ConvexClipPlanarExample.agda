{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.ConvexClipPlanar.
--
-- f(x, y) = x + y − 1 on the segment from A = (0,0) to B = (2,0):
-- f A = −1 < 0 < 1 = f B, κ = 1/(f B − f A) = 1/2, and the crossing
-- κ·(−f A · B + f B · A) = (1, 0).  `Cut.cut` gives the same point.
-- The weighted-list form of the midpoint hull witness is also evaluated.
module Arithmetic.ConvexClipPlanarExample where

open import Arithmetic.ConvexClipPlanar
open import Arithmetic.ConvexClipTransport using (QModule; module Clip)
open import Arithmetic.ConvexSplit using (Point; scale; add)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutGeometry using (Hull; gen; mix; Upper)
open import Arithmetic.CutGeometryClip using (Gen⁺)
import Arithmetic.CutGeometryClipping as Old
open import Arithmetic.CutIntersection using (module Cut)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The planar clip is the transport corollary, with the same statement.
same-statement : ∀ f V′ {x} → Upper f (Hull (_∈ V′)) x → Hull (Gen⁺ f V′) x
same-statement = Planar.clip-planar

private
  two : ℚ
  two = + 2 / 1

  half : ℚ
  half = + 1 / 2

φ : AffineForm
φ = affine 1ℚ 1ℚ (-[1+ 0 ] / 1)

A B : Point
A = 0ℚ , 0ℚ
B = two , 0ℚ

0<fB : 0ℚ < AffineForm.eval φ B
0<fB = Q.positive⁻¹ _

fA<0 : AffineForm.eval φ A < 0ℚ
fA<0 = Q.negative⁻¹ _

-- κ·(−f A · B + f B · A) with f A = −1, f B = 1, κ = 1/2
crossing : scale half (add (scale (+ 1 / 1) B) (scale (+ 1 / 1) A)) ≡ (1ℚ , 0ℚ)
crossing = refl

-- Cut.cut is the same point, and `cross-bridge` proves the two agree in general
cut-agrees : Cut.cut φ {B} {A} 0<fB fA<0 ≡ (1ℚ , 0ℚ)
cut-agrees = refl

bridge : scale half (add (scale (+ 1 / 1) B) (scale (+ 1 / 1) A)) ≡ Cut.cut φ {B} {A} 0<fB fA<0
bridge = Planar.cross-bridge φ {B} {A} 0<fB fA<0 half refl

-- normalisation: the list [1/2·A, 1/2·B] gives a binary-mix hull witness for (1, 0)
module Midpoint where
  V′ : List Point
  V′ = A ∷ B ∷ []
  open Clip QPlane (Form φ) 1ℚ
  open Item

  ws : List (Item (_∈ V′))
  ws = item half (Q.nonNegative⁻¹ half) A (here refl)
     ∷ item half (Q.nonNegative⁻¹ half) B (there (here refl)) ∷ []

  midpoint : Hull (_∈ V′) (1ℚ , 0ℚ)
  midpoint = Planar.conv→hull φ (ws , refl , refl)

  -- and back: the witness is a weighted list with total mass 1
  back : Conv (_∈ V′) (1ℚ , 0ℚ)
  back = Planar.hull→conv φ midpoint
