{-# OPTIONS --safe --without-K #-}
-- The width bound of Arithmetic.HullWidthGlue for the hull polygon of a list of sites.
--
-- Let R : HullRep sites be a polygon whose vertices are sites, with edges es and
-- ℓ e the length of e in K. Every hypothesis of `HullWidthGlue.width-bound` holds:
--
--   per-edge wire law  quarter (Σ_sectors signedW e) ≈ fr (ℓ e)   (CroftonTwoSite.wire-quarter),
--       because each edge is a gap x − y of two sites (HullSites.edge-gaps), a pair
--       difference up to sign. The sign is irrelevant on the sectors, where there are no ties
--       (CroftonDiagonalPrice.signedW-flip). A zero edge has length 0 and weight 0.
--   per-sector bound   Σ_edges signedW e (A , B) ≤ Gw sites (A , B)   (HullSectorBound.sector-bound),
--       because sectors satisfy 0 < cross A B (CroftonArcs.sectors-strict) and are Compat with
--       all gaps and edges (HullSites).
--
-- Theorem `hull-width-bound`. For every division map q,
--       wL ≤ q (half (Σ_edges fr (ℓ e)))  ⇒  wL ≤ q (half W*).
-- The hypothesis says that wL is at most q of half the perimeter of the hull polygon
-- (Arithmetic.PolygonWidth: width = half perimeter). The Crofton integral W* of the width of
-- the sites (Arithmetic.CroftonCanonicalFacts) therefore dominates the hull width. No further
-- assumption is made.
module Arithmetic.HullInstantiate where

import Arithmetic.CroftonCanonicalFacts as CF
import Arithmetic.CroftonDiagonalPrice as CD
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.ClipArcsArith using (dot-neg)
open import Arithmetic.CroftonArcs using (sectors-strict)
open import Arithmetic.CroftonStrict using (SP)
open import Arithmetic.CroftonCyclicSum using (neg-⊟)
open import Arithmetic.CroftonSectors using (Compat; pairDiffs; sectors; 0v; _⊟_; tie⇒equal) renaming (_⊞_ to _⊞v_)
import Arithmetic.HullSectorBound as HSB
import Arithmetic.HullWidthGlue as HG
open import Arithmetic.HullPolygon using (HullRep)
open import Arithmetic.HullSites
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecWeightEv as W
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg; edges; vertices)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
import Data.Product.Properties as ProdP
import Data.Rational.Base as ℚ
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

private
  vec≟ : (u v : Vec) → Dec (u ≡ v)
  vec≟ = ProdP.≡-dec Q._≟_ Q._≟_

  dot0 : ∀ u → dot u 0v ≡ 0ℚ
  dot0 (u₁ , u₂) = go u₁ u₂
    where
    go : ∀ u₁ u₂ → u₁ ℚ.* 0ℚ ℚ.+ u₂ ℚ.* 0ℚ ≡ 0ℚ
    go = solve-∀

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK; lengths)
  private
    infix 4 _≈_
    _≈_ = CP._≈_ K E
    fr = CP.fr K E
    _⊞_ = CP._⊞_ K E
    quarter = CW.quarter K E
    sumL = HG.sumL K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; signedW-neg; sumW)
    open CT.WithTotal K E tl using (wire-quarter)
    open CD.WithTotal K E tl using (signedW-flip)
    open HSB.WithTotal K E tl using (sector-bound; wt-zero)

    private
      sumW≈sumL : ∀ e ps → sumW e ps ≈ sumL (λ s → signedW e s) ps
      sumW≈sumL e []       = ≈-refl {fr 0#}
      sumW≈sumL e (s ∷ ps) = CP.⊞-congʳ K E {signedW e s} {sumW e ps} {sumL (λ s → signedW e s) ps} (sumW≈sumL e ps)

      -- the zero edge has weight 0 on every sector
      signedW-0 : ∀ s → signedW 0v s ≈ fr 0#
      signedW-0 (A , B) = subst (λ w → w ≈ fr 0#) (sym (signedW-neg 0v A B ¬pos)) (wt-zero A B)
        where
        ¬pos : ¬ (0ℚ ℚ.< dot (A ⊞v B) 0v)
        ¬pos h = Q.<-irrefl (sym (dot0 (A ⊞v B))) h

      sumL-0′ : ∀ (ps : List (Vec × Vec)) → sumL (λ s → signedW 0v s) ps ≈ fr 0#
      sumL-0′ ps = ≈-trans {sumL (λ s → signedW 0v s) ps} {sumL (λ _ → fr 0#) ps} {fr 0#}
        (HG.sumL-cong K E {f = λ s → signedW 0v s} {g = λ _ → fr 0#} {xs = ps} signedW-0) (HG.sumL-0 K E ps)

    private
      len-0 : ∀ {ℓ} → IsLenK 0v ℓ → ℓ ≡ 0#
      len-0 l = LengthLaws.len-unique lengths l (LengthLaws.len-zero lengths)

    wire-zero : ∀ sites {ℓ} → IsLenK 0v ℓ → quarter (sumL (λ s → signedW 0v s) (sectors sites)) ≈ fr ℓ
    wire-zero sites {ℓ} lE rewrite len-0 lE =
      ≈-trans {quarter (sumL (λ s → signedW 0v s) (sectors sites))} {quarter (fr 0#)} {fr 0#}
        (CW.quarter-cong K E {sumL (λ s → signedW 0v s) (sectors sites)} {fr 0#} (sumL-0′ (sectors sites)))
        (TS.quarter-0 K E)

    -- An orientation-free wire law: the gap x − y of two sites.
    private
      flip-all : ∀ ps {p} → p ≢ 0v → All (λ s → Compat (proj₁ s) (proj₂ s) p) ps → All SP ps →
        All (λ s → signedW (neg p) s ≈ signedW p s) ps
      flip-all []       nz []        []        = []
      flip-all (s ∷ ps) {p} nz (c ∷ cs) (sp ∷ sps) =
        signedW-flip (proj₁ s) (proj₂ s) p (λ h → nz (tie⇒equal {proj₁ s} {proj₂ s} {p} c (λ z → Q.<⇒≢ sp (sym z)) (sym h)))
        ∷ flip-all ps nz cs sps

    wire-gap : ∀ sites {x y ℓ} → x ∈ sites → y ∈ sites → IsLenK (x ⊟ y) ℓ →
      quarter (sumL (λ s → signedW (x ⊟ y) s) (sectors sites)) ≈ fr ℓ
    wire-gap sites {x} {y} {ℓ} x∈ y∈ lE with vec≟ (x ⊟ y) 0v
    ... | yes z = subst (λ v → quarter (sumL (λ s → signedW v s) (sectors sites)) ≈ fr ℓ) (sym z)
                    (wire-zero sites (subst (λ v → IsLenK v ℓ) z lE))
    ... | no nz with pair-cases sites x∈ y∈
    ...   | inj₁ refl = ⊥-elim (nz (⊟-self x))
    ...   | inj₂ (inj₁ d) =
      ≈-trans {quarter (sumL (λ s → signedW (x ⊟ y) s) (sectors sites))} {quarter (sumW (x ⊟ y) (sectors sites))} {fr ℓ}
        (CW.quarter-cong K E {sumL (λ s → signedW (x ⊟ y) s) (sectors sites)} {sumW (x ⊟ y) (sectors sites)}
          (≈-sym {sumW (x ⊟ y) (sectors sites)} {sumL (λ s → signedW (x ⊟ y) s) (sectors sites)} (sumW≈sumL (x ⊟ y) (sectors sites))))
        (wire-quarter sites d nz lE)
    ...   | inj₂ (inj₂ d) = neg-case (neg-⊟ y x) (nz∘ ) 
      where
      nz∘ : y ⊟ x ≢ 0v
      nz∘ h = nz (trans (sym (neg-⊟ y x)) (trans (cong neg h) refl))
      neg-case : neg (y ⊟ x) ≡ x ⊟ y → y ⊟ x ≢ 0v → quarter (sumL (λ s → signedW (x ⊟ y) s) (sectors sites)) ≈ fr ℓ
      neg-case eq nzp =
        subst (λ v → quarter (sumL (λ s → signedW v s) (sectors sites)) ≈ fr ℓ) eq
          (subst (λ c → quarter (sumL (λ s → signedW (neg (y ⊟ x)) s) (sectors sites)) ≈ fr c) (sym ℓ≡) main)
        where
        lp = proj₂ (tl (y ⊟ x))
        ℓ≡ : ℓ ≡ proj₁ (tl (y ⊟ x))
        ℓ≡ = LengthLaws.len-unique lengths (subst (λ v → IsLenK v ℓ) (sym eq) lE) (LengthLaws.len-neg lengths lp)
        main : quarter (sumL (λ s → signedW (neg (y ⊟ x)) s) (sectors sites)) ≈ fr (proj₁ (tl (y ⊟ x)))
        main =
          ≈-trans {quarter (sumL (λ s → signedW (neg (y ⊟ x)) s) (sectors sites))} {quarter (sumW (y ⊟ x) (sectors sites))} {fr (proj₁ (tl (y ⊟ x)))}
            (CW.quarter-cong K E {sumL (λ s → signedW (neg (y ⊟ x)) s) (sectors sites)} {sumW (y ⊟ x) (sectors sites)}
              (≈-trans {sumL (λ s → signedW (neg (y ⊟ x)) s) (sectors sites)} {sumL (λ s → signedW (y ⊟ x) s) (sectors sites)} {sumW (y ⊟ x) (sectors sites)}
                (HG.sumL-cong∈ K E {f = λ s → signedW (neg (y ⊟ x)) s} {g = λ s → signedW (y ⊟ x) s} {xs = sectors sites}
                  (flip-all (sectors sites) nzp (gap-compat sites y∈ x∈) (sectors-strict sites)))
                (≈-sym {sumW (y ⊟ x) (sectors sites)} {sumL (λ s → signedW (y ⊟ x) s) (sectors sites)} (sumW≈sumL (y ⊟ x) (sectors sites)))))
            (wire-quarter sites d nzp lp)

    -- Per-sector bound on every sector of the site list.
    sector-bounds : ∀ {sites} (R : HullRep sites) →
      (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ sites) →
      All (λ s → HG.Le K E (sumL (λ e → signedW e s) (edges (HullRep.poly R))) (CF.Gw K E tl sites s)) (sectors sites)
    sector-bounds {sites} R vin = All.tabulate λ {s} s∈ →
      sector-bound R vin (proj₁ s) (proj₂ s) (All.lookup (sectors-strict sites) s∈)
        (λ x∈ y∈ → All.lookup (gap-compat sites x∈ y∈) s∈)
        (All.map (edge-compat s∈) (edge-gaps sites (HullRep.base R) (edges (HullRep.poly R)) vin))
      where
      edge-compat : ∀ {e s} → s ∈ sectors sites → (∃ λ x → ∃ λ y → x ∈ sites × y ∈ sites × e ≡ x ⊟ y) → Compat (proj₁ s) (proj₂ s) e
      edge-compat s∈ (x , y , x∈ , y∈ , refl) = All.lookup (gap-compat sites x∈ y∈) s∈

    -- The wire law for every edge of the walk.
    edge-wires : ∀ {sites} (R : HullRep sites) →
      (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ sites) →
      All (λ e → quarter (sumL (λ s → signedW e s) (sectors sites)) ≈ fr (proj₁ (tl e))) (edges (HullRep.poly R))
    edge-wires {sites} R vin = All.map wire (edge-gaps sites (HullRep.base R) (edges (HullRep.poly R)) vin)
      where
      wire : ∀ {e} → (∃ λ x → ∃ λ y → x ∈ sites × y ∈ sites × e ≡ x ⊟ y) →
        quarter (sumL (λ s → signedW e s) (sectors sites)) ≈ fr (proj₁ (tl e))
      wire (x , y , x∈ , y∈ , refl) = wire-gap sites x∈ y∈ (proj₂ (tl (x ⊟ y)))

    module _ (T : OrderedDomain) (D : W.DivMap K E T) where
      open OrderedDomain T using (_≤_)
      open W.DivMap D using (q)

      -- Theorem. The Crofton width integral W* of the sites bounds q of half the perimeter
      -- of a polygon whose vertices are sites.
      hull-width-bound : ∀ {sites} (R : HullRep sites) →
        (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ sites) → ∀ {wL} →
        wL ≤ q (T3.half K E (sumL (λ e → fr (proj₁ (tl e))) (edges (HullRep.poly R)))) →
        wL ≤ q (T3.half K E (CF.W* K E tl sites))
      hull-width-bound {sites} R vin {wL} h =
        subst (λ w → wL ≤ q (T3.half K E (quarter w))) (sym (HG.sumOver≡sumL K E (CF.Gw K E tl sites) (sectors sites)))
          (HG.width-bound K E T D (edges (HullRep.poly R)) (sectors sites) (λ e → proj₁ (tl e)) signedW (CF.Gw K E tl sites)
            (edge-wires R vin) (sector-bounds R vin) h)
