{-# OPTIONS --safe --without-K #-}
-- AddPoint for the half-perimeter wL when the lengths take values in an ordered domain M.
--
-- Over an ordered domain M with an embedding ι : ℚ → M (Arithmetic.OrderedDomainLength), the
-- rational scaling is t ⊙ a = ι t · a. Multiplication by ι ½ ≥ 0 is monotone
-- (Arithmetic.OrderedDomain.Lemmas.*-monoˡ-≤-nonneg), so `HalfMono` holds and the hypothesis of
-- Arithmetic.WListSegment disappears:
--
--   Theorem `half-mono`.      x ≤ y → ι ½ · x ≤ ι ½ · y.
--   Theorem `addPoint-domain`. wL (x ∷ A) ≥ wL A for every list A, for lengths in M.
--
-- `HalfMono` is not a consequence of the laws of an ordered abelian group with Scaling
-- (cone {0} ∪ (1,∞) in ℚ), so it is needed for abstract carriers.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Product.Base using (Σ; proj₁; proj₂)
module Arithmetic.WListDomain (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v)) where

open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.WListMono as WM
import Arithmetic.WListPrice as WLP
import Arithmetic.WListSegment as WS
open import Data.Rational.Base using (½)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (trans; sym)

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι; ι-0; ι-≤)
  open Lemmas M using (*-monoˡ-≤-nonneg)
  G = Len.group
  Sc = Len.scaling

  D : DistribOverSum G Sc
  D a x y = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) x y

  ℓ = λ e → proj₁ (total e)
  isℓ = λ e → proj₂ (total e)

half-mono : ∀ {x y} → x RD.≤ y → (ι ½ RD.* x) RD.≤ (ι ½ RD.* y)
half-mono = *-monoˡ-≤-nonneg (ι ½) (Lemmas.≤-trans M (Lemmas.≤-reflexive M (sym ι-0)) (ι-≤ (Q.nonNegative⁻¹ ½)))

-- Theorem.
addPoint-domain : WLP.AddPoint G Len.lengths Sc D Len.homogeneous ℓ isℓ
addPoint-domain = WS.addPoint-total G Len.lengths Sc D Len.homogeneous ℓ isℓ half-mono
