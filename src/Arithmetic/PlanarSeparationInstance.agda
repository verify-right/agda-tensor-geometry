{-# OPTIONS --safe --without-K #-}
-- The planar separation record of Arithmetic.Zonogon, discharged.
--
-- `PlanarHull.InHull A x` (weighted lists of points of A) and the generic
-- `Conv (∈L A) x` of the convex calculus over the rational plane describe the
-- same set: the two list representations differ only in how a weight and its
-- nonnegativity proof are packaged (`hull↔conv`).  Decidable membership
-- (Arithmetic.PlanarHullDec) and the separating direction
-- (Arithmetic.Separation) therefore give a `PlanarSeparation`, and the
-- statements of Arithmetic.Zonogon conditional on it become unconditional:
--
--   support-ext   if every upper bound of B bounds A, then conv A ⊆ conv B;
--   zonogon-set   a zonogon point is a difference of two points of K;
--   zonogon-iff   Σ [0, eᵢ] = K + (−K)  (the zonogon identity).
--
-- Standard: Schneider, Convex Bodies: The Brunn–Minkowski Theory, Thm 1.7.1
-- and Section 3.5; Carathéodory's theorem for the finite decision.
module Arithmetic.PlanarSeparationInstance where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.ConvexMinkowski
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PlanarHull as H using (InHull; Admissible)
open import Arithmetic.PlanarHullDec using (dec)
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges; dot)
import Arithmetic.Separation as S
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (Dec; map′)
open import Relation.Nullary.Negation.Core using (¬_)

open QModule QPlane
open Calc QPlane
open Mink QPlane

private
  toItems : ∀ {A} (ws : List H.Weighted) → All (Admissible A) ws → List (Item (∈L A))
  toItems [] [] = []
  toItems ((w , p) ∷ ws) ((nn , m) ∷ as) = item w nn p m ∷ toItems ws as

  mass-to : ∀ {A} ws (as : All (Admissible A) ws) → mass (toItems ws as) ≡ H.mass ws
  mass-to [] [] = refl
  mass-to ((w , p) ∷ ws) ((nn , m) ∷ as) = cong (w +_) (mass-to ws as)

  comb-to : ∀ {A} ws (as : All (Admissible A) ws) → ⟦ toItems ws as ⟧ ≡ H.comb ws
  comb-to [] [] = refl
  comb-to ((w , p) ∷ ws) ((nn , m) ∷ as) = cong (add (scale w p)) (comb-to ws as)

  fromItems : ∀ {A} → List (Item (∈L A)) → List H.Weighted
  fromItems [] = []
  fromItems (item w _ p _ ∷ is) = (w , p) ∷ fromItems is

  adm-from : ∀ {A} (is : List (Item (∈L A))) → All (Admissible A) (fromItems is)
  adm-from [] = []
  adm-from (item w nn p m ∷ is) = (nn , m) ∷ adm-from is

  mass-from : ∀ {A} (is : List (Item (∈L A))) → H.mass (fromItems is) ≡ mass is
  mass-from [] = refl
  mass-from (item w _ _ _ ∷ is) = cong (w +_) (mass-from is)

  comb-from : ∀ {A} (is : List (Item (∈L A))) → H.comb (fromItems is) ≡ ⟦ is ⟧
  comb-from [] = refl
  comb-from (item w _ p _ ∷ is) = cong (add (scale w p)) (comb-from is)

hull→conv : ∀ {A x} → InHull A x → Conv (∈L A) x
hull→conv (ws , as , m , c) = toItems ws as , trans (mass-to ws as) m , trans (comb-to ws as) c

conv→hull : ∀ {A x} → Conv (∈L A) x → InHull A x
conv→hull (is , m , c) = fromItems is , adm-from is , trans (mass-from is) m , trans (comb-from is) c

-- The separation interface for finite planar point lists, unconditionally.
planarSeparation : PlanarSeparation
planarSeparation = record
  { dec = λ A x → map′ hull→conv conv→hull (dec A x)
  ; sep = λ A x ¬c → let u , lt = S.sep A x (λ h → ¬c (hull→conv h)) in u , λ {b} m → lt b m
  }

support-ext′ : ∀ (A B : List Vec) →
  (∀ u c → (∀ {b} → b ∈ B → dot u b ≤ c) → ∀ {a} → a ∈ A → dot u a ≤ c) →
  ∀ {x} → Conv (∈L A) x → Conv (∈L B) x
support-ext′ = support-ext planarSeparation

-- Theorem R26 (unconditional).  Σ[0, eᵢ] = K + (−K): the zonogon of the
-- edges of a closed polygon is the set of differences of points of its hull.
zonogon-identity : ∀ (P : Polygon) p {z} →
  (Zono (edges P) z → Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x
    × Conv (∈L (vertices p (edges P))) y × x ⊕ neg1 ⊙ y ≡ z) × ((Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x
    × Conv (∈L (vertices p (edges P))) y × x ⊕ neg1 ⊙ y ≡ z) → Zono (edges P) z)
zonogon-identity = zonogon-iff planarSeparation
