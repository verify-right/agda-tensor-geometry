{-# OPTIONS --safe --without-K #-}
-- Lemmas on lists of sites and dot products used in the price of an EPR wire.
-- The theorem is `Arithmetic.CroftonSpectatorWireTheorem.spectator-wire-price`.
--
--   tail-from, sorted-xy   In a sorted list, x before y gives R x y.
--   pd-mem                 x − y is a pair difference when x occurs before y.
--   dot-⊟′                 ⟨m, p − q⟩ = ⟨m,p⟩ − ⟨m,q⟩.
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
