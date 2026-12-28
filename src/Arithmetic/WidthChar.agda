{-# OPTIONS --safe --without-K #-}
-- Width characterisation (R27): 2 W(K) = Σ ‖eᵢ‖ whenever K + (−K) is the
-- zonogon Σ [0,eᵢ].
--
-- Conditional result. Bodies are an abstract type with a Minkowski sum, a
-- reflection and a width W : Body → V. The hypotheses are
--
--   additive     W(A ⊕ B) = W A + W B             (Minkowski additivity)
--   reflect      W(⊖ K) = W K                      (point reflection)
--   point        W(pt) = 0
--   segment      W(seg e) = ‖e‖ for IsLen e a      (A.6(b), discharged for
--                                                   edge lists in WidthLaws)
--   zonogon      K ⊕ ⊖K = Z es                     (R26, a hypothesis here)
--
-- where Z [] = pt and Z (e ∷ es) = seg e ⊕ Z es. Conclusion: W K = (1/2) Σ ‖eᵢ‖,
-- using only the length laws and halving (Arithmetic.Halving).
-- Not proved here: R26 itself, and Minkowski additivity of the perimeter width.
-- Without additivity, no finite direction average is calibrated on segments.
module Arithmetic.WidthChar where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.WidthCharSetoid using (BodySetoid)
open import Data.List.Base using (List; []; _∷_)
import Data.Rational.Base as R
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

record BodyAlgebra (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) : Set₁ where
  open OrderedAbelianGroup G
  open LengthLaws L
  field
    Body : Set
    _⊕_  : Body → Body → Body
    ⊖_   : Body → Body
    pt   : Body
    seg  : Point → Body
    W    : Body → Carrier
    additive : ∀ A B → W (A ⊕ B) ≡ W A + W B
    reflect  : ∀ K → W (⊖ K) ≡ W K
    point    : W pt ≡ 0#
    segment  : ∀ {e a} → IsLen e a → W (seg e) ≡ a

-- A body algebra is a body setoid for ≈ = ≡: the zonogon width Z, W-zonogon,
-- twice-W and R27 are those of Arithmetic.WidthCharSetoid.BodySetoid, which
-- holds the single proof. W-zonogon : W (Z es) ≡ p, twice-W and R27 are
-- unchanged statements with ≈ = _≡_.
fromBodyAlgebra : ∀ {G L} → BodyAlgebra G L → BodySetoid G L
fromBodyAlgebra B = record
  { Body = Body; _≈_ = _≡_; _⊕_ = _⊕_; ⊖_ = ⊖_; pt = pt; seg = seg; W = W
  ; W-cong = cong W; additive = additive; reflect = reflect; point = point; segment = segment }
  where open BodyAlgebra B

module BodyAlgebraLaws {G L} (B : BodyAlgebra G L) = BodySetoid (fromBodyAlgebra B)
