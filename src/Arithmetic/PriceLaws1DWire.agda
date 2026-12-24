{-# OPTIONS --safe --without-K #-}
-- The hypothesis list of Arithmetic.A10AllFinal2.Hyps‴ is unsatisfiable.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Theorem `Hyps-⊥`. Let δL be a ListPrice (so δL {x} = 0) and P an Assemble.Price with P.price = δL.
-- If δL satisfies the wire law of a pair, eL {p, q} ≤ 0 (A10FlatGen.Wire), then P does not satisfy
-- `PriceLaws1D`. For p = (0, cy), q = (1, cy) the wire law gives ι 1 = |pq| = wL {p, q} ≤ δL {p, q},
-- and `cut-sub` for the cut {p, q} = {p} ∪ {q} gives δL {p, q} ≤ 0
-- (Arithmetic.PriceLaws1DCut.cut-sub⇒⊥). The three fields `pair-wire`, `price-eq`, `laws1D` of
-- `Hyps‴` therefore contradict one another, for every δL, not only δL = wL. The repair is a common
-- point in `A10Collinear.Line.Cut`, which both cuts of the trace have.
import Arithmetic.A10FlatGen as FlatGen
open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.ConvexSplit using (diff)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthLaws using (LengthLaws)
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PriceLaws1DCut using (cut-sub⇒⊥)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.TriplePriceLeaf using (pair-wL)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; _∷_; [])
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; _+_; _-_) renaming (_<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (from-yes)

module Arithmetic.PriceLaws1DWire (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (D : DistribOverSum (Lengths.group M EM) (Lengths.scaling M EM))
  (ℓ : Vec → OrderedDomain.Carrier M) (isℓ : ∀ e → Lengths.IsLenK M EM e (ℓ e))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι; ι-0; ι-*; ι-≤)
  module A = Assemble M EM cx cy ρ 0<ρ
  module Ln = Line M EM cx cy ρ 0<ρ
  module FG = FlatGen M EM total D ℓ isℓ

  norm-1 : ∀ y → norm² (diff (1ℚ , y) (0ℚ , y)) ≡ 1ℚ * 1ℚ
  norm-1 y = trans (cong (λ t → (1ℚ - 0ℚ) * (1ℚ - 0ℚ) + t * t) (Q.+-inverseʳ y)) refl

Hyps-⊥ : (δL : List Vec → RD.Carrier) (lp : LP.ListPrice Len.group δL) (P : A.Price) →
  (∀ Z → A.Price.price P Z ≡ δL Z) → Ln.PriceLaws1D P → FG.Wire δL lp → ⊥
Hyps-⊥ δL lp P price-eq laws pw = cut-sub⇒⊥ M EM cx cy ρ 0<ρ P laws pt lower
  where
  open Lemmas M using (≤-trans; ≤-reflexive)
  module O = Over Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total δL lp
  open LP.ListPrice lp using (point)
  open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
  open OrderedAbelianGroup Len.group using (_-_; split-excess; +-monoˡ-≤; +-identityˡ)

  pt : ∀ x → A.Price.price P (x ∷ []) RD.≤ RD.0#
  pt x = ≤-reflexive (trans (price-eq (x ∷ [])) (point x))

  len1 : ℓ (diff (1ℚ , cy) (0ℚ , cy)) ≡ ι 1ℚ
  len1 = LengthLaws.len-unique Len.lengths (isℓ _) (Len.mkLen (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (from-yes (0ℚ Q.≤? 1ℚ))))
    (trans (sym (ι-* 1ℚ 1ℚ)) (cong ι (sym (norm-1 cy)))))

  Z : List Vec
  Z = (0ℚ , cy) ∷ (1ℚ , cy) ∷ []

  wle : O.wL Z RD.≤ δL Z
  wle = ≤-trans (≤-reflexive (split-excess (O.wL Z) (δL Z)))
    (≤-trans (+-monoˡ-≤ (δL Z) (pw (0ℚ , cy) (1ℚ , cy))) (≤-reflexive (+-identityˡ (δL Z))))

  lower : ι 1ℚ RD.≤ A.Price.price P Z
  lower = ≤-trans (≤-reflexive (sym (trans (pair-wL Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total δL lp (0ℚ , cy) (1ℚ , cy)) len1)))
    (≤-trans wle (≤-reflexive (sym (price-eq Z))))
