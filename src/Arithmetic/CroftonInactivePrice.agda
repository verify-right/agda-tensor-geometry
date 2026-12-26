{-# OPTIONS --safe --without-K #-}
-- Removing inactive sites preserves every price coefficient except possibly
-- rank one when the sectors are held fixed. The rank-one exception accounts
-- for gaps before the first active site and after the last.
module Arithmetic.CroftonInactivePrice where

import Arithmetic.CroftonCalibration as Cal
open import Arithmetic.CroftonDedupCuts using (SetDet)
open import Arithmetic.CroftonDedupSector using (sector-inj)
import Arithmetic.CroftonEqualRankPrice as ER
open import Arithmetic.CroftonFilterOrder using (filter-order)
open import Arithmetic.CroftonInactiveCuts using (inactive-cuts)
open import Arithmetic.CroftonOrderOn using (orderOn-↭)
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonPrice using (cutTerms)
import Arithmetic.CroftonRefine as CR
open import Arithmetic.CroftonSectors using (_⊟_; orderOn; sectors) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; []; _∷_; filterᵇ; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; subst; trans)

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open CS.WithTotal K E tl using (wt)
  open CR.WithTotal K E tl using (priceOver)
  open TS.WithTotal K E tl using (sectorTerms; price)
  open ER.WithTotal K E tl using (split)
  private
    infix 4 _≈_
    _≈_ = CP._≈_ K E
    coeff = TS.coeff K E

  inactive-price : ∀ (keep : Vec → Bool) rk xs ys → AllPairs _≢_ xs → AllPairs _≢_ ys →
    (∀ x → (x ∈ xs → x ∈ ys × keep x ≡ true) × (x ∈ ys → keep x ≡ true → x ∈ xs)) →
    (∀ L → rk L ≡ rk (filterᵇ keep L)) → rk [] ≡ 1 → rk xs ≡ 1 → SetDet rk →
    ∀ n → n ≢ 1 → coeff n (price rk ys) ≈ coeff n (priceOver rk xs (sectors ys))
  inactive-price keep rk xs ys ux uy mem stable empty full sd n neq =
    Cal.coeff-calibrate-cong K E n (terms ys ss) (terms xs ss) (sum ss (λ h → h))
    where
    ss = sectors ys

    sector : ∀ s → s ∈ ss → coeff n (sectorTerms rk ys s) ≈ coeff n (sectorTerms rk xs s)
    sector (A , B) h =
      subst (λ L → coeff n (sectorTerms rk ys (A , B)) ≈ coeff n (cutTerms rk w _⊟_ [] L))
        ord (inactive-cuts K E keep rk w stable empty (split A B) (orderOn m ys) end n neq)
      where
      m = A ⊞v B
      w = λ d → wt d A B
      ord : filterᵇ keep (orderOn m ys) ≡ orderOn m xs
      ord = filter-order keep m xs ys (sector-inj ys h) ux uy mem
      perm = orderOn-↭ m xs
      end : rk (filterᵇ keep (orderOn m ys)) ≡ 1
      end = trans (cong rk ord) (trans (sd {orderOn m xs} {xs}
        (λ x → ∈-resp-↭ perm , ∈-resp-↭ (↭-sym perm))) full)

    terms : List Vec → List (Vec × Vec) → CP.LogSum (CP.Frac K E)
    terms sites = concatMap (sectorTerms rk sites)

    sum : ∀ ps → (∀ {s} → s ∈ ps → s ∈ ss) → coeff n (terms ys ps) ≈ coeff n (terms xs ps)
    sum [] inc = CP.≈-refl K E {coeff n []}
    sum (s ∷ ps) inc = Cal.coeff-append-cong K E n
      (sectorTerms rk ys s) (sectorTerms rk xs s) (terms ys ps) (terms xs ps)
      (sector s (inc (here refl))) (sum ps (λ h → inc (there h)))
