{-# OPTIONS --safe --without-K #-}
-- The sector facts of the equal-rank Crofton price hold for every list of at least two sites.
--
-- Arithmetic.CroftonEqualRankPrice.equal-rank-price takes a function G on sectors and
-- the hypotheses
--   Facts : on each sector (A , B), width ⊞ width ≈ G (A , B),   (width of the sorted site list)
--   quarter (Σ_sectors G) ≈ W.
-- The three- and four-site modules prove them for the edge-cycle sum W of a convex polygon.
-- Here G is chosen canonically as the doubled width of the sorted list,
--
--   Gw (A , B) = wd ⊞ wd,   wd = wt (last − first) of orderOn (A + B) sites,
--
-- and W* = quarter (Σ_sectors Gw). Then both hypotheses hold by reflexivity for any
-- number of sites ≥ 2, so the price is determined without hull geometry:
--
--   Theorem `canonical-price`.  Every cut of rank r (`EqRank`), all sites satisfy P:
--       price rk sites ≋ (r , half W*) ∷ [].
--
--   Theorem `canonical-dominance`.  For a division map q and a rank weight Λ with 1 ≤ Λ r,
--       wL ≤ q (half W*),  0 ≤ wL   ⇒   wL ≤ ev (price rk sites).
--
-- What is left is the width bound wL ≤ q (half W*), where W* is the Crofton integral of the
-- width of the site list. Mathematically W* is the perimeter of the convex hull of the sites
-- (Cauchy's formula, examples/python/crofton_canonical_width.py tests this for random lists
-- of 2..8 sites; for the crossed cycle p,s,q,t the cyclic edge sum of Arithmetic.CroftonFourSitePrice
-- differs from W*). Its proof needs the hull perimeter wL as a sum over hull edges; that is not formalised here.
module Arithmetic.CroftonCanonicalFacts where

import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonOrderOn as OO
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
open import Arithmetic.CroftonSectors using (_⊟_; sectors; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecWeightEv as W
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭; ↭-length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ; suc; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using () renaming (_≤_ to _≤ℕ_)

module _ (K : OrderedDomain) (E : Embedding K)
         (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open ER.WithTotal K E tl using (Facts; gapW; lastOf; equal-rank-price)
  open ER using (sumOver)
  open TS.WithTotal K E tl using (price)
  open CS.WithTotal K E tl using (wt)
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    _⊞_ = CP._⊞_ K E
    _≈_ = CP._≈_ K E
    quarter = CW.quarter K E
    open OrderedDomain K using (0#)

  -- wt (last − first) of a sorted list on the sector (A , B)
  wd : Vec → Vec → List Vec → Frac
  wd A B []       = fr 0#
  wd A B (a ∷ bs) = wt (lastOf a bs ⊟ a) A B

  -- the canonical doubled width of a sector
  Gw : List Vec → Vec × Vec → Frac
  Gw sites (A , B) = wd A B (orderOn (A ⊞v B) sites) ⊞ wd A B (orderOn (A ⊞v B) sites)

  -- the Crofton integral of the width of a site list
  W* : List Vec → Frac
  W* sites = quarter (sumOver K E (Gw sites) (sectors sites))

  private
    go : ∀ P sites A B L → orderOn (A ⊞v B) sites ≡ L → All P L → 2 ≤ℕ length L →
      Facts P (Gw sites) A B L
    go P sites A B []             e ap ()
    go P sites A B (a ∷ [])       e ap (s≤s ())
    go P sites A B (a ∷ b ∷ bs) e ap _ =
      a , b , bs , refl , ap ,
      subst (λ M → (wd A B (a ∷ b ∷ bs) ⊞ wd A B (a ∷ b ∷ bs)) ≈ (wd A B M ⊞ wd A B M))
        (sym e) (CP.≈-refl K E {wd A B (a ∷ b ∷ bs) ⊞ wd A B (a ∷ b ∷ bs)})

  -- Facts for the canonical G, on every sector
  canonical-facts : ∀ P x y zs → All P (x ∷ y ∷ zs) → ∀ A B →
    Facts P (Gw (x ∷ y ∷ zs)) A B (orderOn (A ⊞v B) (x ∷ y ∷ zs))
  canonical-facts P x y zs ap A B =
    go P (x ∷ y ∷ zs) A B (orderOn (A ⊞v B) (x ∷ y ∷ zs)) refl
      (All-resp-↭ (↭-sym (OO.orderOn-↭ (A ⊞v B) (x ∷ y ∷ zs))) ap)
      (subst (2 ≤ℕ_) (sym (↭-length (OO.orderOn-↭ (A ⊞v B) (x ∷ y ∷ zs)))) (s≤s (s≤s z≤n)))

  -- Theorem. Equal cut ranks: the price is r times half of the Crofton width integral W*.
  canonical-price : ∀ rk r P x y zs → ER.EqRank rk r P → All P (x ∷ y ∷ zs) →
    TS._≋_ K E (price rk (x ∷ y ∷ zs)) ((r , T3.half K E (W* (x ∷ y ∷ zs))) ∷ [])
  canonical-price rk r P x y zs R ap =
    equal-rank-price rk r P (x ∷ y ∷ zs) (Gw (x ∷ y ∷ zs)) (W* (x ∷ y ∷ zs)) R
      (all-sectors P x y zs ap (sectors (x ∷ y ∷ zs)))
      (CP.≈-refl K E {W* (x ∷ y ∷ zs)})
    where
    all-sectors : ∀ P x y zs → All P (x ∷ y ∷ zs) → ∀ ps →
      All (λ s → Facts P (Gw (x ∷ y ∷ zs)) (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) (x ∷ y ∷ zs))) ps
    all-sectors P x y zs ap []             = All.[]
    all-sectors P x y zs ap ((A , B) ∷ ps) = canonical-facts P x y zs ap A B All.∷ all-sectors P x y zs ap ps

  -- Theorem. Dominance of the price over a lower bound wL, given only the width bound.
  module _ (T : OrderedDomain) (D : W.DivMap K E T) (Λ : ℕ → OrderedDomain.Carrier T) where
    open OrderedDomain T using (_≤_) renaming (0# to 0ᵀ; 1# to 1ᵀ)
    open W.DivMap D using (q)

    canonical-dominance : ∀ rk r P x y zs wL → ER.EqRank rk r P → All P (x ∷ y ∷ zs) →
      wL ≤ q (T3.half K E (W* (x ∷ y ∷ zs))) → 0ᵀ ≤ wL → 1ᵀ ≤ Λ r →
      wL ≤ W.ev K E T D Λ (price rk (x ∷ y ∷ zs))
    canonical-dominance rk r P x y zs wL R ap w≤q 0≤w 1≤Λ =
      W.equal-rank-dominance K E T D Λ {price rk (x ∷ y ∷ zs)} {r} {T3.half K E (W* (x ∷ y ∷ zs))} {wL}
        (canonical-price rk r P x y zs R ap) w≤q 0≤w 1≤Λ
