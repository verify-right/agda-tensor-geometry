{-# OPTIONS --safe --without-K #-}

-- placeholder header
open import Data.Nat.Base using (ℕ; suc)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Product.Base using (Σ)
import Arithmetic.PreflatPriceRank

module Arithmetic.PreflatCroftonInstance (k′ : ℕ) (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
  (WN : Arithmetic.PreflatPriceRank.WeightsNonneg K E tl) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (_≟v_; dedupSites)
open import Arithmetic.CroftonSectors using (_⊟_)
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonPrice as CP
open import Arithmetic.FracOrderedGroup using (fracOrdered)
open import Arithmetic.Preflat using (module Over)
open import Arithmetic.PreflatPosition (suc k′)
open import Arithmetic.PreflatPositionLaws (suc k′)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 (suc k′)
  using (world; ⟨_⟩ᵒ; _⊗ᵒ_; _≲ᵒ_; IsZeroᵒ; Obj)
import Arithmetic.PreflatPricePush as PP
import Arithmetic.PreflatPriceRank as PR
open import Arithmetic.PreflatSiteRank (suc k′) using (siteRank; siteRank-wire)
import Arithmetic.PrimeVec as PV
import Arithmetic.PrimeVecCarrier as PC
import Arithmetic.PrimeVecEvFrac as VF
open import Data.Nat.Base using (_*_; _≤_)
open import Data.Product.Base using (_,_; _×_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_; tabulate)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

private
  G = fracOrdered K E
  module V = PV G
  module VC = PC G
  module VM = CommutativeMonoid VC.vecMonoid
  module PPT = PP.WithTotal (suc k′) K E tl
  module RT = PR K E tl

F : Place Point → Obj → V.Vec
F = PPT.F

F-zero : ∀ y {X} → IsZeroᵒ X → F y X V.≐ V.𝟎
F-zero y {X} z = RT.ev-zero (RT.Tri-price {λ a _ _ → a ≡ 0} (siteRank y X) (siteRank y X) (siteRank y X)
  (λ L → siteRank-zero y L {X} z) (tabulate y))

mul : ∀ y {X Y} → ¬ IsZeroᵒ X → ¬ IsZeroᵒ Y → F y (X ⊗ᵒ Y) V.≐ F y X V.⊕ F y Y
mul y {X} {Y} nx ny = RT.ev-mul (RT.Tri-price {λ a b c → a ≡ b * c × 1 ≤ b × 1 ≤ c}
  (siteRank y (X ⊗ᵒ Y)) (siteRank y X) (siteRank y Y)
  (λ L → siteRank-⊗ y L X Y , siteRank-positive y L {X} nx , siteRank-positive y L {Y} ny) (tabulate y))

mono : ∀ y {X Y} → ¬ IsZeroᵒ X → X ≲ᵒ Y → F y X V.≤v F y Y
mono y {X} {Y} nx r = RT.ev-mono
  (RT.Tri-price {λ a b _ → 1 ≤ a × a ≤ b} (siteRank y X) (siteRank y Y) (siteRank y Y)
    (λ L → siteRank-positive y L {X} nx , siteRank-mono y L {X} {Y} r) (tabulate y))
  (RT.Tri-weights (RT.Tri-price {λ _ _ _ → ⊤} (λ _ → 1) (siteRank y X) (siteRank y X) (λ _ → tt) (tabulate y))
    (WN (tabulate y)))
