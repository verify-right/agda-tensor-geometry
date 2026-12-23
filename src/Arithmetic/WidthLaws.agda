{-# OPTIONS --safe --without-K #-}
-- The width laws A.6(b) and A.6(c) of Eto, The Integers We Thought We Knew,
-- for polygons given by edge lists, with W = (1/2) ⊙ per
-- (Arithmetic.PolygonPerimeter).
--
-- Discharged here, over any length laws and any scaling distributing over the
-- group sum:
--   A.6(b)  W of a segment [p,q] is ‖p − q‖        (`segment-W`)
--   A.6(c)  W(Z⁺) + W(Z⁻) = W(Z) + W(K) for a cut of Z along a chord, when the
--           boundary of Z is the path A followed by the path B, the cut
--           polygons are A closed by the chord and B closed by the chord, and
--           K is the chord                           (`cut-identity`)
--
-- Not discharged: that the two pieces of a convex polygon cut by a line have
-- this edge-list form (clipping geometry), that Z⁺ ∪ Z⁻ pieces are the hulls
-- named by the `widths` field of Arithmetic.FiniteHullBound.CutWitness, and
-- A.6(a) (W is a function of the hull: W is defined here on the boundary
-- walk of the hull, so a set of sites needs its hull boundary first).
module Arithmetic.WidthLaws where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G)
  (S : Scaling G) (D : DistribOverSum G S) where
  open OrderedAbelianGroup G
  open LengthLaws L
  open Width G L S D using (W; segment-W)

  private
    shuffle : ∀ a b l → (a + l) + (b + l) ≡ (a + b) + (l + l)
    shuffle a b l = trans (+-assoc a l (b + l))
      (trans (cong (a +_) (trans (sym (+-assoc l b l))
        (trans (cong (_+ l) (+-comm l b)) (+-assoc b l l))))
      (sym (+-assoc a b (l + l))))

  -- A.6(c) on edge lists. A is the path of Z on one side of the cut, B the
  -- path on the other; s = sumV A is the chord.
  cut-identity : ∀ {A B a b l} → Per G L A a → Per G L B b → IsLen (sumV A) l →
    Per G L (A ++ neg (sumV A) ∷ []) (a + (l + 0#)) ×
    Per G L (B ++ sumV A ∷ []) (b + (l + 0#)) ×
    Per G L (A ++ B) (a + b) ×
    (W (a + (l + 0#)) + W (b + (l + 0#))) ≡ (W (a + b) + l)
  cut-identity {A} {B} {a} {b} {l} PA PB C =
    per-++ G L PA (cons (len-neg C) nil)
    , per-++ G L PB (cons C nil)
    , per-++ G L PA PB
    , proof
    where
    open Scaling S
    half : ∀ x y → W (x + y) ≡ W x + W y
    half x y = D _ x y
    proof : (W (a + (l + 0#)) + W (b + (l + 0#))) ≡ (W (a + b) + l)
    proof = trans (cong₂ _+_ (cong W (cong (a +_) (+-identityʳ l))) (cong W (cong (b +_) (+-identityʳ l))))
      (trans (sym (half _ _))
        (trans (cong W (shuffle a b l))
          (trans (half _ _) (cong (W (a + b) +_) (segment-W-same C)))))
      where
      segment-W-same : IsLen (sumV A) l → W (l + l) ≡ l
      segment-W-same _ = sym (halve G S D refl)
