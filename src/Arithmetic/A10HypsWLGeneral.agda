{-# OPTIONS --safe --without-K #-}
-- The hypothesis list `A10AllFinal6.Hyps⁺⁺` and its instance for δL = wL, over any ordered domain.
-- Stated generally so that no concrete carrier is unfolded while comparing types; `A10HypsWL` applies it to Rad.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10HypsWLGeneral (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

import Arithmetic.A10ColOffData as ColOff
open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A10Collinear⁺ using (module Line⁺)
open import Arithmetic.A6toA10 using (module Assemble)
import Arithmetic.ListPrice as LP
import Arithmetic.ListPriceCutSub as CS0
import Arithmetic.WidthColOff as WidthColOff
import Arithmetic.WidthFlat as WidthFlat
import Arithmetic.WidthPrice as WidthPrice
import Arithmetic.WListPrice as WListPrice
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong₂; subst₂)

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι)

  D : DistribOverSum Len.group Len.scaling
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (total e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (total e)

  module A = Assemble M EM cx cy ρ 0<ρ
  module Ln = Line M EM cx cy ρ 0<ρ
  module Lp = Line⁺ M EM cx cy ρ 0<ρ
  module CO = ColOff M EM NI hr total cx cy ρ 0<ρ x xs
  module CS = CS0 Len.group
  module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ
  module WCO = WidthColOff M EM NI hr total cx cy ρ 0<ρ x xs
  module WPr = WidthPrice M EM total D ℓ isℓ cx cy ρ 0<ρ
  module WF = WidthFlat M EM total D ℓ isℓ cx cy ρ 0<ρ

-- The fields of `A10AllFinal6.Hyps⁺⁺`, over M.
record Hyps : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice Len.group δL
    Hy : CO.HypU δL listPrice
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    laws1D : Lp.PriceLaws1D⁺ P
    pair-wire : CO.WireU δL listPrice

-- `A10AllFinal5.laws⁺-of`, over M.
laws⁺-of : ∀ {δL} (lp : LP.ListPrice Len.group δL) (P : A.Price) → (∀ Z → A.Price.price P Z ≡ δL Z) →
  (∀ {Z} → Ln.OnLine Z → RD._≤_ (A.Price.price P Z) (Ln.w Z)) → Lp.PriceLaws1D⁺ P
laws⁺-of {δL} lp P eq flat = record { cut-sub = cs ; flat≤ = flat }
  where
  open Lp using (Cut⁺)
  cs : ∀ {Z Z′ Z⁻} → Cut⁺ Z Z′ Z⁻ → RD._≤_ (A.Price.price P Z) (RD._+_ (A.Price.price P Z′) (A.Price.price P Z⁻))
  cs c = subst₂ RD._≤_ (sym (eq _)) (sym (cong₂ RD._+_ (eq _) (eq _)))
    (CS.cut-sub lp (λ m → subst₂ RD._≤_ (eq _) (eq _) (A.Price.mono P m)) (Cut⁺.cover c)
      (proj₁ (proj₂ (Cut⁺.common c))) (proj₂ (proj₂ (Cut⁺.common c))))

hyps-wL : WCO.OpenFacts → Hyps
hyps-wL O = record
  { δL = WP.wL
  ; listPrice = WCO.listPrice O
  ; Hy = WCO.hy O
  ; P = P
  ; price-eq = λ _ → refl
  ; laws1D = laws⁺-of (WCO.listPrice O) P (λ _ → refl) (WF.flat-wL AP SB)
  ; pair-wire = WCO.wire O
  }
  where
  AP = proj₁ O
  SB = proj₁ (proj₂ O)
  P = WPr.price-wL AP SB
