{-# OPTIONS --safe --without-K #-}
-- The candidate price δL = wL (the width of the hull polygon) in the hypotheses of Lemma A.10.
--
-- Eto, The Integers We Thought We Knew, Lemmas A.8-A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- With δL = wL the excess eL Z = wL Z − δL Z is 0 for every list (`eL-zero`), so A.9 and A.10
-- are trivial for this price. The module records which hypotheses of
-- Arithmetic.A9Induction.Over‴.Hyp‴ and Arithmetic.A10AllFinal2.Hyps‴ the width satisfies.
-- Assumptions: `AddPoint` and `Sub` (Arithmetic.WListPrice), which give `ListPrice wL`.
--
-- Proved here:
--   eL-zero        eL Z ≡ 0;
--   pair-wire      eL {p, q} ≤ 0 (Flat.PairWire), the wire law of a pair;
--   leaf           the field `triple` of Over‴.LeafLaws, 0 ≤ eL {a, b, c};
--   triple-wL      TriplePriceLaw wL for non-collinear triples (equality, Lemma A.6(b));
--   triple-law     TriplePriceLaw wL (stated expanded: the alias exhausts the heap) from the
--                  collinear case `Collinear-wL` as an assumption.
-- `Collinear-wL` (wL {a, b, c} ≤ ½ ⊙ (|ab| + |bc| + |ca|) for collinear a, b, c) holds by the
-- triangle inequality |pq| ≤ |pr| + |rq| once ½ ⊙ − is monotone; Arithmetic.OrderedGroup.Scaling
-- has no monotonicity law, so it is an assumption here. It is not needed for `leaf`.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthPriceHyps
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

open import Arithmetic.A10FlatOffline using (module Flat)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.ListWidthChain using (module Chain)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PolygonPerimeter using (module Width)
open import Arithmetic.TriplePriceLeaf using (tri-wL)
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP
open import Data.List.Base using (_∷_; [])
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Relation.Nullary.Negation using (¬_)

open OrderedAbelianGroup G renaming (Carrier to V)
open WP using (wL; AddPoint; Sub)

module _ (AP : AddPoint) (SB : Sub) where
  private
    lp = WP.wList-ListPrice AP SB
    module O = Over G L S D H ℓ isℓ total wL lp
    module F = Flat G L S D H ℓ isℓ total wL lp
    open Chain G L S D H ℓ isℓ using (T)
    open Width G L S D using (W)

  eL-zero : ∀ Z → O.eL Z ≡ 0#
  eL-zero Z = +-inverseʳ (wL Z)

  pair-wire : F.PairWire
  pair-wire p q = ≤-reflexive (eL-zero (p ∷ q ∷ []))

  -- The field `triple` of Over‴.LeafLaws.
  leaf : ∀ a b c → 0# ≤ O.eL (a ∷ b ∷ c ∷ [])
  leaf a b c = ≤-reflexive (sym (eL-zero (a ∷ b ∷ c ∷ [])))

  triple-wL : ∀ {a b c} → ¬ (orient a b c ≡ 0ℚ) → wL (a ∷ b ∷ c ∷ []) ≤ W (T a b c)
  triple-wL {a} {b} {c} n = ≤-reflexive (tri-wL G L S D H ℓ isℓ total wL lp {a} {b} {c} n)

  Collinear-wL : Set
  Collinear-wL = ∀ a b c → orient a b c ≡ 0ℚ → wL (a ∷ b ∷ c ∷ []) ≤ W (T a b c)

  private
    triple-dec : Collinear-wL → ∀ a b c → Dec (orient a b c ≡ 0ℚ) → wL (a ∷ b ∷ c ∷ []) ≤ W (T a b c)
    triple-dec col a b c (yes h) = col a b c h
    triple-dec col a b c (no n) = triple-wL {a} {b} {c} n

  triple-law : Collinear-wL → ∀ a b c → wL (a ∷ b ∷ c ∷ []) ≤ W (T a b c)
  triple-law col a b c = triple-dec col a b c (orient a b c Q.≟ 0ℚ)
