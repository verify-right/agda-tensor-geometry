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
open import Arithmetic.PolygonPerimeter using (Per; module Width) 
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

  Z : List Point → Body
  Z []       = pt
  Z (e ∷ es) = seg e ⊕ Z es

  -- W of the zonogon is the sum of the edge lengths.
  W-zonogon : ∀ {es p} → Per G L es p → W (Z es) ≡ p
  W-zonogon Per.nil = point
  W-zonogon (Per.cons l r) = trans (additive _ _) (cong₂ _+_ (segment l) (W-zonogon r))

  -- R27, conditional on the zonogon identity K ⊕ ⊖K = Z es.
  twice-W : ∀ {K es p} → K ⊕ (⊖ K) ≡ Z es → Per G L es p → W K + W K ≡ p
  twice-W {K} eq P = trans (cong (W K +_) (sym (reflect K)))
    (trans (sym (additive K (⊖ K))) (trans (cong W eq) (W-zonogon P)))

  module _ (S : Scaling G) (D : DistribOverSum G S) where
    open Scaling S
    R27 : ∀ {K es p} → K ⊕ (⊖ K) ≡ Z es → Per G L es p → W K ≡ R.½ ⊙ p
    R27 eq P = halve G S D (twice-W eq P)
