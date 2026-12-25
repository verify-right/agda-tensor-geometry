{-# OPTIONS --safe --without-K #-}
-- Refinement invariance of the finite Crofton price.
--
-- The price of the sites over a list of sectors is the formal sum of the sector
-- terms (Arithmetic.CroftonTwoSitePrice.price). Replace each sector (A , B) by the
-- consecutive subsectors of a chain A = C₀, C₁, …, Cₖ = B. Then
--
--   (1) if the sites keep their order on (A , B) (`SiteCompat`) and each subsector
--       (C , D) has C + D = sA + tB with s, t > 0, its sorted list of sites is that
--       of (A , B) (Arithmetic.CroftonRefineOrder.orderOn-interior), hence its cut
--       ranks and gaps are those of (A , B);
--   (2) for a gap d the weights wt d Cᵢ Cᵢ₊₁ sum to wt d A B
--       (Arithmetic.CroftonSum.sumAdj-telescope);
--   (3) the coefficient of rank n is linear in the gap weight, so the subsectors
--       of (A , B) contribute the coefficient of (A , B).
--
-- Theorem `refine-price`: the price over the refined sector list is ≋ the price over
-- the sector list. This is invariance under refinement of the sectors for the same
-- sites and the same labelled cuts, not invariance under a change of placement.
module Arithmetic.CroftonRefine where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
open CP using (LogSum; cutTerms)
open import Arithmetic.CroftonRefineOrder using (comb; orderOn-interior)
open import Arithmetic.CroftonSectors using (_⊟_; adj; orderOn; Compat) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
import Algebra.Solver.CommutativeMonoid as Sol
import Arithmetic.CroftonFracMonoid as FM
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec)

------------------------------------------------------------------------
-- Cut terms are a weight applied to a skeleton of (rank , gap) pairs

skel : (List Point → ℕ) → List Point → List Point → List (ℕ × Point)
skel rk pre []           = []
skel rk pre (p ∷ [])     = []
skel rk pre (p ∷ q ∷ ps) = (rk (pre ++ p ∷ []) , q ⊟ p) ∷ skel rk (pre ++ p ∷ []) (q ∷ ps)

withW : ∀ {W : Set} → (Point → W) → List (ℕ × Point) → LogSum W
withW w = map (λ t → proj₁ t , w (proj₂ t))

cutTerms-skel : ∀ {W : Set} (rk : List Point → ℕ) (w : Point → W) pre L →
  cutTerms rk w _⊟_ pre L ≡ withW w (skel rk pre L)
cutTerms-skel rk w pre []           = refl
cutTerms-skel rk w pre (p ∷ [])     = refl
cutTerms-skel rk w pre (p ∷ q ∷ ps) = cong (_ ∷_) (cutTerms-skel rk w (pre ++ p ∷ []) (q ∷ ps))

-- The subsectors of (A , B): consecutive pairs of a chain from A to B.
chainOf : (Vec × Vec → List Vec) → Vec × Vec → List (Vec × Vec)
chainOf cs (A , B) = adj (A ∷ cs (A , B) ++ B ∷ [])

-- The sectors of the sites keep the order of the sites on the closed sector.
SiteCompat : List Vec → Vec × Vec → Set
SiteCompat sites (A , B) = ∀ p q → p ∈ sites → q ∈ sites → Compat A B (p ⊟ q)

-- (C , D) lies strictly inside (A , B): C + D = sA + tB with s, t > 0.
Inside : Vec × Vec → Vec × Vec → Set
Inside (A , B) (C , D) = Σ ℚ λ s → Σ ℚ λ t → (0ℚ < s) × (0ℚ < t) × (C ⊞v D ≡ comb s t A B)

-- Subsectors inside a sector with compatible sites sort the sites alike.
order-inherited : ∀ sites s s′ → SiteCompat sites s → Inside s s′ →
  orderOn (proj₁ s′ ⊞v proj₂ s′) sites ≡ orderOn (proj₁ s ⊞v proj₂ s) sites
order-inherited sites (A , B) (C , D) cp (s , t , hs , ht , eq) =
  trans (cong (λ m → orderOn m sites) eq) (sym (orderOn-interior sites hs ht cp))

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK)
  open CP.Frac
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}
    ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
    ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}
    quarter = CW.quarter K E
    pick : ∀ {r n : ℕ} → Dec (r ≡ n) → Frac → Frac
    pick = TS.pick K E
    open Sol (FM.fracCM K E) using (solve; _⊕_; _⊜_)

  -- coefficient of rank n of the calibrated terms with gap weight w
  Cf : ℕ → (Point → Frac) → List (ℕ × Point) → Frac
  Cf n w sk = TS.coeff K E n (TS.calibrate K E (withW w sk))

  Cf-cong : ∀ n (w w′ : Point → Frac) sk → (∀ g → w g ≈ w′ g) → Cf n w sk ≈ Cf n w′ sk
  Cf-cong n w w′ []             h = ≈-refl {fr 0#}
  Cf-cong n w w′ ((r , g) ∷ sk) h =
    ⊞-cong {pick d (quarter (w g))} {pick d (quarter (w′ g))} {Cf n w sk} {Cf n w′ sk}
      (TS.pick-cong K E d {quarter (w g)} {quarter (w′ g)} (CW.quarter-cong K E {w g} {w′ g} (h g)))
      (Cf-cong n w w′ sk h)
    where d = r ℕP.≟ n

  Cf-zero : ∀ n sk → Cf n (λ _ → fr 0#) sk ≈ fr 0#
  Cf-zero n []             = ≈-refl {fr 0#}
  Cf-zero n ((r , g) ∷ sk) =
    ≈-trans {pick d (quarter (fr 0#)) ⊞ Cf n (λ _ → fr 0#) sk} {fr 0# ⊞ fr 0#} {fr 0#}
      (⊞-cong {pick d (quarter (fr 0#))} {fr 0#} {Cf n (λ _ → fr 0#) sk} {fr 0#}
        (≈-trans {pick d (quarter (fr 0#))} {pick d (fr 0#)} {fr 0#}
          (TS.pick-cong K E d {quarter (fr 0#)} {fr 0#} (TS.quarter-0 K E)) (TS.pick-0 K E d))
        (Cf-zero n sk))
      (CS.⊞F-zeroʳ K E (fr 0#))
    where d = r ℕP.≟ n

  -- the coefficient is additive in the weight
  Cf-add : ∀ n (w w′ : Point → Frac) sk → Cf n (λ g → w g ⊞ w′ g) sk ≈ Cf n w sk ⊞ Cf n w′ sk
  Cf-add n w w′ []             = ≈-sym {fr 0# ⊞ fr 0#} {fr 0#} (CS.⊞F-zeroʳ K E (fr 0#))
  Cf-add n w w′ ((r , g) ∷ sk) =
    ≈-trans {pick d (quarter (w g ⊞ w′ g)) ⊞ Cf n (λ g → w g ⊞ w′ g) sk}
      {(pick d (quarter (w g)) ⊞ pick d (quarter (w′ g))) ⊞ (Cf n w sk ⊞ Cf n w′ sk)}
      {(pick d (quarter (w g)) ⊞ Cf n w sk) ⊞ (pick d (quarter (w′ g)) ⊞ Cf n w′ sk)}
      (⊞-cong {pick d (quarter (w g ⊞ w′ g))} {pick d (quarter (w g)) ⊞ pick d (quarter (w′ g))}
        {Cf n (λ g → w g ⊞ w′ g) sk} {Cf n w sk ⊞ Cf n w′ sk}
        (≈-sym {pick d (quarter (w g)) ⊞ pick d (quarter (w′ g))} {pick d (quarter (w g ⊞ w′ g))}
          (≈-trans {pick d (quarter (w g)) ⊞ pick d (quarter (w′ g))} {pick d (quarter (w g) ⊞ quarter (w′ g))}
            {pick d (quarter (w g ⊞ w′ g))}
            (TS.pick-⊞ K E d (quarter (w g)) (quarter (w′ g)))
            (TS.pick-cong K E d {quarter (w g) ⊞ quarter (w′ g)} {quarter (w g ⊞ w′ g)} (TS.quarter-⊞ K E (w g) (w′ g)))))
        (Cf-add n w w′ sk))
      (shuffle (pick d (quarter (w g))) (pick d (quarter (w′ g))) (Cf n w sk) (Cf n w′ sk))
    where
    d = r ℕP.≟ n
    shuffle : ∀ a b c e → (a ⊞ b) ⊞ (c ⊞ e) ≈ (a ⊞ c) ⊞ (b ⊞ e)
    shuffle = solve 4 (λ a b c e → (a ⊕ b) ⊕ (c ⊕ e) ⊜ (a ⊕ c) ⊕ (b ⊕ e)) refl

  -- sum of the weights of a list of sectors
  sumFam : ∀ {S : Set} → (S → Point → Frac) → List S → Point → Frac
  sumFam W []       g = fr 0#
  sumFam W (s ∷ ps) g = W s g ⊞ sumFam W ps g

  -- Subsectors with one skeleton: their terms have the coefficient of the summed weight.
  concat-sum : ∀ {S : Set} n (W : S → Point → Frac) sk ps →
    TS.coeff K E n (TS.calibrate K E (concatMap (λ s → withW (W s) sk) ps)) ≈ Cf n (sumFam W ps) sk
  concat-sum n W sk []       = ≈-sym {Cf n (λ _ → fr 0#) sk} {fr 0#} (Cf-zero n sk)
  concat-sum n W sk (s ∷ ps) =
    ≈-trans {TS.coeff K E n (TS.calibrate K E (concatMap (λ s → withW (W s) sk) (s ∷ ps)))}
      {Cf n (W s) sk ⊞ Cf n (sumFam W ps) sk} {Cf n (sumFam W (s ∷ ps)) sk}
      (≈-trans {TS.coeff K E n (TS.calibrate K E (withW (W s) sk ++ concatMap (λ s → withW (W s) sk) ps))}
        {Cf n (W s) sk ⊞ TS.coeff K E n (TS.calibrate K E (concatMap (λ s → withW (W s) sk) ps))}
        {Cf n (W s) sk ⊞ Cf n (sumFam W ps) sk}
        (ER.coeff-calibrate-++ K E n (withW (W s) sk) (concatMap (λ s → withW (W s) sk) ps))
        (⊞-congʳ {Cf n (W s) sk} {TS.coeff K E n (TS.calibrate K E (concatMap (λ s → withW (W s) sk) ps))}
          {Cf n (sumFam W ps) sk} (concat-sum n W sk ps)))
      (≈-sym {Cf n (sumFam W (s ∷ ps)) sk} {Cf n (W s) sk ⊞ Cf n (sumFam W ps) sk}
        (Cf-add n (W s) (sumFam W ps) sk))

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; sumAdj; sumAdj-telescope)
    open TS.WithTotal K E tl using (sectorTerms)
    private lastV = CS.WithTotal.lastV K E tl

    -- sumAdj is the sum of the sector weights
    sumAdj-fam : ∀ g ps → sumAdj g ps ≡ sumFam (λ s h → wt h (proj₁ s) (proj₂ s)) ps g
    sumAdj-fam g []             = refl
    sumAdj-fam g ((A , B) ∷ ps) = cong (wt g A B ⊞_) (sumAdj-fam g ps)

    lastV-snoc : ∀ x xs y → lastV x (xs ++ y ∷ []) ≡ y
    lastV-snoc x []       y = refl
    lastV-snoc x (z ∷ xs) y = lastV-snoc z xs y

    -- (2) the weights of the subsectors of (A , B) sum to the weight of (A , B)
    chain-weight : ∀ cs A B g →
      sumFam (λ s h → wt h (proj₁ s) (proj₂ s)) (chainOf cs (A , B)) g ≈ wt g A B
    chain-weight cs A B g =
      subst (λ x → x ≈ wt g A B) (sumAdj-fam g (chainOf cs (A , B)))
        (subst (λ y → sumAdj g (adj (A ∷ cs (A , B) ++ B ∷ [])) ≈ CP._⊟_ K E (CR′.φV g A) (CR′.φV g y))
          (lastV-snoc A (cs (A , B)) B)
          (sumAdj-telescope g A (cs (A , B) ++ B ∷ [])))
      where module CR′ = CR.WithTotal K E tl

    ----------------------------------------------------------------
    -- (1) + (3) one sector

    -- Subsectors sorting the sites as L has the terms of the weight skeleton of L.
    terms-skel : ∀ rk sites L ps → All (λ s → orderOn (proj₁ s ⊞v proj₂ s) sites ≡ L) ps →
      concatMap (sectorTerms rk sites) ps
      ≡ concatMap (λ s → withW (λ g → wt g (proj₁ s) (proj₂ s)) (skel rk [] L)) ps
    terms-skel rk sites L []             []         = refl
    terms-skel rk sites L ((C , D) ∷ ps) (eq ∷ eqs) =
      cong₂ _++_
        (trans (cong (λ M → cutTerms rk (λ d → wt d C D) _⊟_ [] M) eq) (cutTerms-skel rk (λ d → wt d C D) [] L))
        (terms-skel rk sites L ps eqs)

    -- The subsectors ps of (A , B) contribute the coefficients of (A , B).
    refine-sector : ∀ rk sites A B L ps → All (λ s → orderOn (proj₁ s ⊞v proj₂ s) sites ≡ L) ps →
      (∀ g → sumFam (λ s h → wt h (proj₁ s) (proj₂ s)) ps g ≈ wt g A B) →
      ∀ n → TS.coeff K E n (TS.calibrate K E (concatMap (sectorTerms rk sites) ps))
            ≈ Cf n (λ g → wt g A B) (skel rk [] L)
    refine-sector rk sites A B L ps eqs hw n =
      subst (λ M → TS.coeff K E n (TS.calibrate K E M) ≈ Cf n (λ g → wt g A B) (skel rk [] L))
        (sym (terms-skel rk sites L ps eqs))
        (≈-trans {TS.coeff K E n (TS.calibrate K E (concatMap (λ s → withW (λ g → wt g (proj₁ s) (proj₂ s)) (skel rk [] L)) ps))}
          {Cf n (sumFam (λ s h → wt h (proj₁ s) (proj₂ s)) ps) (skel rk [] L)} {Cf n (λ g → wt g A B) (skel rk [] L)}
          (concat-sum n (λ s h → wt h (proj₁ s) (proj₂ s)) (skel rk [] L) ps)
          (Cf-cong n (sumFam (λ s h → wt h (proj₁ s) (proj₂ s)) ps) (λ g → wt g A B) (skel rk [] L) hw))

    ----------------------------------------------------------------
    -- (4) all sectors

    -- Price of the sites over a list of sectors; `price rk sites = priceOver rk sites (sectors sites)`.
    priceOver : (List Point → ℕ) → List Point → List (Vec × Vec) → LogSum Frac
    priceOver rk sites secs = TS.calibrate K E (concatMap (sectorTerms rk sites) secs)

    price-++ : ∀ rk sites xs ys n →
      TS.coeff K E n (priceOver rk sites (xs ++ ys))
      ≈ TS.coeff K E n (priceOver rk sites xs) ⊞ TS.coeff K E n (priceOver rk sites ys)
    price-++ rk sites xs ys n =
      subst (λ M → TS.coeff K E n (TS.calibrate K E M)
                   ≈ TS.coeff K E n (priceOver rk sites xs) ⊞ TS.coeff K E n (priceOver rk sites ys))
        (sym (LP.concatMap-++ (sectorTerms rk sites) xs ys))
        (ER.coeff-calibrate-++ K E n (concatMap (sectorTerms rk sites) xs) (concatMap (sectorTerms rk sites) ys))

    -- Theorem. Replacing each sector of `secs` by the subsectors of a chain inside it
    -- does not change the price. `Inside` and `SiteCompat` are the hypotheses of the
    -- inherited site order (1).
    refine-price : ∀ rk sites (cs : Vec × Vec → List Vec) secs →
      All (λ s → SiteCompat sites s × All (Inside s) (chainOf cs s)) secs →
      TS._≋_ K E (priceOver rk sites (concatMap (chainOf cs) secs)) (priceOver rk sites secs)
    refine-price rk sites cs []             []              n = ≈-refl {fr 0#}
    refine-price rk sites cs ((A , B) ∷ secs) ((cp , ins) ∷ hs) n =
      ≈-trans {TS.coeff K E n (priceOver rk sites (chainOf cs (A , B) ++ concatMap (chainOf cs) secs))}
        {Cf n (λ g → wt g A B) (skel rk [] L) ⊞ TS.coeff K E n (priceOver rk sites secs)}
        {TS.coeff K E n (priceOver rk sites ((A , B) ∷ secs))}
        (≈-trans {TS.coeff K E n (priceOver rk sites (chainOf cs (A , B) ++ concatMap (chainOf cs) secs))}
          {TS.coeff K E n (priceOver rk sites (chainOf cs (A , B))) ⊞ TS.coeff K E n (priceOver rk sites (concatMap (chainOf cs) secs))}
          {Cf n (λ g → wt g A B) (skel rk [] L) ⊞ TS.coeff K E n (priceOver rk sites secs)}
          (price-++ rk sites (chainOf cs (A , B)) (concatMap (chainOf cs) secs) n)
          (⊞-cong {TS.coeff K E n (priceOver rk sites (chainOf cs (A , B)))} {Cf n (λ g → wt g A B) (skel rk [] L)}
            {TS.coeff K E n (priceOver rk sites (concatMap (chainOf cs) secs))} {TS.coeff K E n (priceOver rk sites secs)}
            (refine-sector rk sites A B L (chainOf cs (A , B)) (inherited cp (chainOf cs (A , B)) ins) (chain-weight cs A B) n)
            (refine-price rk sites cs secs hs n)))
        (≈-sym {TS.coeff K E n (priceOver rk sites ((A , B) ∷ secs))}
          {Cf n (λ g → wt g A B) (skel rk [] L) ⊞ TS.coeff K E n (priceOver rk sites secs)}
          (≈-trans {TS.coeff K E n (priceOver rk sites ((A , B) ∷ secs))}
            {TS.coeff K E n (TS.calibrate K E (sectorTerms rk sites (A , B))) ⊞ TS.coeff K E n (priceOver rk sites secs)}
            {Cf n (λ g → wt g A B) (skel rk [] L) ⊞ TS.coeff K E n (priceOver rk sites secs)}
            (ER.coeff-calibrate-++ K E n (sectorTerms rk sites (A , B)) (concatMap (sectorTerms rk sites) secs))
            (subst (λ x → TS.coeff K E n (TS.calibrate K E (sectorTerms rk sites (A , B))) ⊞ TS.coeff K E n (priceOver rk sites secs)
                          ≈ x ⊞ TS.coeff K E n (priceOver rk sites secs))
              (cong (λ M → TS.coeff K E n (TS.calibrate K E M)) (cutTerms-skel rk (λ d → wt d A B) [] L))
              (≈-refl {TS.coeff K E n (TS.calibrate K E (sectorTerms rk sites (A , B))) ⊞ TS.coeff K E n (priceOver rk sites secs)}))))
      where
      L = orderOn (A ⊞v B) sites
      inherited : SiteCompat sites (A , B) → ∀ ps → All (Inside (A , B)) ps →
        All (λ s → orderOn (proj₁ s ⊞v proj₂ s) sites ≡ L) ps
      inherited cp []       []       = []
      inherited cp (s′ ∷ ps) (i ∷ is) = order-inherited sites (A , B) s′ cp i ∷ inherited cp ps is
