{-# OPTIONS --safe --without-K #-}

-- Adding directions to the angular grid preserves the price as long
-- as the list of sites used for cuts stays fixed.
module Arithmetic.CroftonPriceOnFinerGrid where

open import Arithmetic.ConvexSplit using (scale)
open import Arithmetic.CroftonCalibration using (append-cong; calibrate-cong)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRefine as R
open import Arithmetic.CroftonRefine using (SiteCompat)
import Arithmetic.CroftonRefineRays as RR
open import Arithmetic.CroftonSectorAlignment using (SameRay; SameSector)
import Arithmetic.CroftonSectorScale as Scale
open import Arithmetic.CroftonSectors using (adj; sectors; _⊟_)
open import Arithmetic.CroftonSiteCompat using (sectors-siteCompat-all)
open import Arithmetic.CroftonSiteRefinement using (Refinement; site-refinement)
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (dot)
open import Data.List.Base using ([]; _∷_; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Rational.Base using (0ℚ; _≤_; _+_; _*_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂; subst)

private
  dot-scale : ∀ c a e → dot (scale c a) e ≡ c * dot a e
  dot-scale c (a , b) (x , y) =
    trans (cong₂ _+_ (Q.*-assoc c a x) (Q.*-assoc c b y)) (sym (Q.*-distribˡ-+ c (a * x) (b * y)))

  signs : ∀ a x e → SameRay a x →
    (0ℚ ≤ dot a e → 0ℚ ≤ dot x e) × (dot a e ≤ 0ℚ → dot x e ≤ 0ℚ)
  signs a .(scale c a) e (c , p , refl) =
    (λ h → Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ c)))
      (Q.≤-trans (mono h) (Q.≤-reflexive (sym (dot-scale c a e))))) ,
    (λ h → Q.≤-trans (Q.≤-reflexive (dot-scale c a e))
      (Q.≤-trans (mono h) (Q.≤-reflexive (Q.*-zeroʳ c))))
    where
    mono : ∀ {u v} → u ≤ v → c * u ≤ c * v
    mono = Q.*-monoˡ-≤-nonNeg c {{nonNegative (Q.<⇒≤ p)}}

  compatible : ∀ sites s t → SameSector s t → SiteCompat sites s → SiteCompat sites t
  compatible sites (a , b) (x , y) (ax , by) cp u v i j
    with cp u v i j | signs a x (u ⊟ v) ax | signs b y (u ⊟ v) by
  ... | inj₁ (p , q) | f , _ | g , _ = inj₁ (f p , g q)
  ... | inj₂ (p , q) | _ , f | _ , g = inj₂ (f p , g q)

  transport : ∀ sites {ss ts} → Pointwise SameSector ss ts →
    All (SiteCompat sites) ss → All (SiteCompat sites) ts
  transport sites [] [] = []
  transport sites {s ∷ _} {t ∷ _} (st ∷ rest) (cp ∷ cps) =
    compatible sites s t st cp ∷ transport sites rest cps

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open Scale.WithTotal K E tl using (sector-scale)
  open TS.WithTotal K E tl using (price; sectorTerms)
  open R.WithTotal K E tl using (priceOver)
  open RR.WithTotalRays K E tl using (price-refines)
  private
    infix 4 _≋_
    _≋_ = TS._≋_ K E
    coeff = TS.coeff K E

    aligned : ∀ rk xs ss ts → Pointwise SameSector ss ts → All (SiteCompat xs) ss →
      concatMap (sectorTerms rk xs) ss ≋ concatMap (sectorTerms rk xs) ts
    aligned rk xs [] [] [] [] n = refl
    aligned rk xs (s ∷ ss) (t ∷ ts) (st ∷ rest) (cp ∷ cps) =
      append-cong K E {sectorTerms rk xs s} {sectorTerms rk xs t}
        {concatMap (sectorTerms rk xs) ss} {concatMap (sectorTerms rk xs) ts}
        (sector-scale rk xs s t cp st) (aligned rk xs ss ts rest cps)

    refine : ∀ rk xs ys → Refinement xs ys → priceOver rk xs (sectors ys) ≋ price rk xs
    refine rk xs ys (c , f , pw , sub , eq) =
      subst (λ ts → priceOver rk xs ts ≋ price rk xs) eq λ n →
        CP.≈-trans K E {coeff n (priceOver rk xs (adj f))} {coeff n (priceOver rk xs (adj c))}
          {coeff n (price rk xs)}
          (price-refines rk xs sub (transport xs pw cp) n)
          (sym (calibrate-cong K E {concatMap (sectorTerms rk xs) (sectors xs)}
            {concatMap (sectorTerms rk xs) (adj c)} (aligned rk xs (sectors xs) (adj c) pw cp) n))
      where cp = sectors-siteCompat-all xs

  price-on-finer-grid : ∀ rk xs ys → (∀ {x} → x ∈ xs → x ∈ ys) →
    priceOver rk xs (sectors ys) ≋ price rk xs
  price-on-finer-grid rk xs ys inc = refine rk xs ys (site-refinement xs ys inc)
