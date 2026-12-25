{-# OPTIONS --safe --without-K #-}
-- Sector terms of an EPR wire: after dropping the rank-1 terms, the cut terms
-- of one sector are the gaps between the legs a and b of the wire, and their
-- sum is the signed weight of the pair difference a − b.
--
-- See Arithmetic.CroftonSpectatorWire for the statement and the proof outline.
module Arithmetic.CroftonSpectatorWirePrice where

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
open import Arithmetic.CroftonSpectatorSplit {Point} using (Unique; unique-↭)
open import Arithmetic.CroftonSpectatorWire
import Arithmetic.CroftonStrict as CS′
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _-_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)

-- The wire is symmetric in its legs.
wire-sym : ∀ {rk u v d} → Wire rk u v d → Wire rk v u d
wire-sym w = record
  { sep₁ = Wire.sep₂ w ; sep₂ = Wire.sep₁ w
  ; neu = λ S a b → Wire.neu w S b a ; both = λ S a b → Wire.both w S b a }

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier)
  open Lengths K E using (IsLenK)
  private
    Frac = CP.Frac K E
    infix 4 _≈_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; signedW-pos; signedW-neg; sumW)
    open ER.WithTotal K E tl using (gapW; split)
    sumF = ER.sumF K E
    termsOf = ER.termsOf K E
    Shape = ER.Shape K E
    open TS.WithTotal K E tl using (sectorTerms)

    ----------------------------------------------------------------
    -- Sign lemma. Let e = a − b ≠ 0, and let x, y be the legs a, b in an order
    -- with ⟨m,x⟩ ≤ ⟨m,y⟩, where m = A + B and (A , B) is compatible with e.
    -- Then wt (y − x) is the signed weight of e on the sector.

    sign-lemma : ∀ A B a b → Compat A B (a ⊟ b) → cross A B ≢ 0ℚ → a ⊟ b ≢ 0v →
      ∀ x y → ((x ≡ a × y ≡ b) ⊎ (x ≡ b × y ≡ a)) → dot (A ⊞v B) x ≤ dot (A ⊞v B) y →
      wt (y ⊟ x) A B ≡ signedW (a ⊟ b) (A , B)
    sign-lemma A B a b cp c≢0 nz .a .b (inj₁ (refl , refl)) h =
      trans (cong (λ v → wt v A B) (TS.⊟-flip a b))
        (sym (signedW-neg (a ⊟ b) A B (TS.gap-nonpos (A ⊞v B) a b h)))
    sign-lemma A B a b cp c≢0 nz .b .a (inj₂ (refl , refl)) h =
      sym (signedW-pos (a ⊟ b) A B (TS.gap-pos (A ⊞v B) a b n))
      where
      m = A ⊞v B
      n : ¬ (dot m a ≤ dot m b)
      n ab = nz (tie⇒equal {A} {B} {a ⊟ b} cp c≢0 tie)
        where
        eq : dot m a ≡ dot m b
        eq = Q.≤-antisym ab h
        tie : dot m (a ⊟ b) ≡ 0ℚ
        tie = trans (dot-⊟′ m a b) (trans (cong (λ z → z - dot m b) eq) (Q.+-inverseʳ (dot m b)))
