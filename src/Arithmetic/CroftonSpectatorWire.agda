{-# OPTIONS --safe --without-K #-}
-- The finite Crofton price of any number of sites for an EPR wire.
--
-- Let a tensor network be an EPR pair of dimension d between the legs at the
-- sites u ≠ v, with trivial (dimension 1) spectators at the other sites. A cut S
-- has rank d if it separates u from v and rank 1 otherwise
-- (Arithmetic.CroftonSpectatorSector.Wire). Then the price is that of the wire:
--
-- Theorem `spectator-wire-price`. For a repetition-free list of sites containing
-- u ≠ v, d ≠ 1, ℓ the length of v − u in K, and every rank n ≠ 1,
--
--   coeff n (price rk sites) ≈ coeff n ((d , fr ℓ) ∷ [])        i.e. ‖v−u‖ · log₂ d.
--
-- The terms of rank 1 have the value λ(1) = 0 and are not compared.
-- For n = 2 sites this is `Arithmetic.CroftonTwoSitePrice.two-site-price`.
--
-- Proof. On a sector (A , B) the sites are sorted by ⟨A+B,·⟩ (orderOn). The gaps
-- between consecutive sites, from the first x of u, v to the second y, have the
-- prefixes separating u from v, hence rank d. All other cuts have rank 1
-- (Arithmetic.CroftonSpectatorCuts). By additivity of the weight in the gap
-- (Arithmetic.CroftonWeightAlgebra.wt-add) the gaps telescope to wt (y − x).
-- This is the signed weight of the pair difference e = u − v or v − u of the
-- sector. By `wire-quarter`, a quarter of the sum of signed weights over the
-- sectors is ‖e‖.
module Arithmetic.CroftonSpectatorWire where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonArcs as CA
import Arithmetic.CroftonComplete as CC
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonOrderOn as OO
import Arithmetic.CroftonPrice as CP
open CP using (cutTerms)
open import Arithmetic.CroftonSectors using (_⊟_; 0v; sectors; orderOn; pairDiffs; tie⇒equal; Compat) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSpectatorCuts as SC
open import Arithmetic.CroftonSpectatorSector
open import Arithmetic.CroftonSpectatorSplit {Point} using (Unique; Split; split-two; unique-↭)
import Arithmetic.CroftonStrict as CS′
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
import Data.List.Membership.Propositional.Properties as MP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_; _+_; _-_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

------------------------------------------------------------------------
-- Lists: sortedness, positions in the list of sites

-- the tail of a sorted list from any of its elements on
tail-from : ∀ {R : Point → Point → Set} L₁ {z M} → AllPairs R (L₁ ++ z ∷ M) → AllPairs R (z ∷ M)
tail-from []        a        = a
tail-from (p ∷ L₁) (_ ∷ t) = tail-from L₁ t

-- x before y in a sorted list
sorted-xy : ∀ {R : Point → Point → Set} L₁ {x L₂ y L₃} → AllPairs R (L₁ ++ x ∷ L₂ ++ y ∷ L₃) → R x y
sorted-xy {R} L₁ {x} {L₂} {y} {L₃} s with tail-from L₁ s
... | ax ∷ _ = All.lookup ax (MP.∈-++⁺ʳ L₂ (here refl))

-- the pair difference of two sites, in the order of the sites
pd-mem : ∀ S₁ x S₂ y S₃ → (x ⊟ y) ∈ pairDiffs (S₁ ++ x ∷ S₂ ++ y ∷ S₃)
pd-mem []        x S₂ y S₃ = MP.∈-++⁺ˡ (MP.∈-map⁺ (λ q → x ⊟ q) (MP.∈-++⁺ʳ S₂ (here refl)))
pd-mem (p ∷ S₁) x S₂ y S₃ = MP.∈-++⁺ʳ _ (pd-mem S₁ x S₂ y S₃)

-- dot with a difference
dot-⊟′ : ∀ m p q → dot m (p ⊟ q) ≡ dot m p - dot m q
dot-⊟′ (m₁ , m₂) (p₁ , p₂) (q₁ , q₂) = go m₁ m₂ p₁ p₂ q₁ q₂
  where
  go : ∀ m₁ m₂ p₁ p₂ q₁ q₂ → m₁ * (p₁ - q₁) + m₂ * (p₂ - q₂) ≡ (m₁ * p₁ + m₂ * p₂) - (m₁ * q₁ + m₂ * q₂)
  go = solve-∀
