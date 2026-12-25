{-# OPTIONS --safe --without-K #-}
-- Theorem `spectator-wire-price`. The finite Crofton price of any number of sites
-- for an EPR wire between two legs, with trivial spectators.
--
-- Setting. sites is a repetition-free list of points, u ≠ v are two of them, and
-- rk is the rank of the cut at a set S of sites:
--
--   rk S = d   if S contains exactly one of u, v,
--   rk S = 1   otherwise,
--
-- with d ≠ 1 (Arithmetic.CroftonSpectatorSector.Wire). Let ℓ be the length of
-- v − u. Then for every n ≠ 1
--
--   coeff n (price rk sites) ≈ coeff n ((d , fr ℓ) ∷ [])        ("‖v − u‖ · log₂ d").
--
-- Rank-1 terms have the value λ(1) = 0 and are not compared (n = 1 is excluded).
-- For two sites this is `Arithmetic.CroftonTwoSitePrice.two-site-price`.
--
-- Proof, per sector (A , B) with m = A + B (Arithmetic.CroftonSpectatorWirePrice):
--   1. The sites sorted by ⟨m,·⟩ are a permutation of the sites (CroftonOrderOn).
--   2. Their cut terms of rank d are the gaps between u and v
--      (CroftonSpectatorCuts.spectator-cuts); the other terms have rank 1.
--   3. The gaps add up to wt (y − x) (wt-add), which is the signed weight of
--      u − v on the sector (sign-lemma).
-- Over all sectors, a quarter of the sum of signed weights is ‖u − v‖
-- (CroftonTwoSite.wire-quarter, the finite form of Crofton's formula).
module Arithmetic.CroftonSpectatorWireTheorem where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonArcs as CA
import Arithmetic.CroftonComplete as CC
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (_⊟_; 0v; sectors; orderOn; pairDiffs; Compat) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSpectatorCuts as SC
open import Arithmetic.CroftonSpectatorSector
open import Arithmetic.CroftonSpectatorSplit {Point} using (Unique; Split; split-two)
open import Arithmetic.CroftonSpectatorWire using (pd-mem)
import Arithmetic.CroftonSpectatorWirePrice as WP
open WP using (wire-sym)
import Arithmetic.CroftonStrict as CS′
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec)
open import Data.Empty using (⊥-elim)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK; lengths)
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
    coeff = TS.coeff K E
    calibrate = TS.calibrate K E
    pick = TS.pick K E
    quarter = CW.quarter K E

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; sumW)
    open ER.WithTotal K E tl using ()
    open TS.WithTotal K E tl using (sectorTerms; price)
    open CT.WithTotal K E tl using (wire-quarter)

    ----------------------------------------------------------------
    -- Sums over the sectors

    sumOver : (Vec × Vec → Frac) → List (Vec × Vec) → Frac
    sumOver = ER.sumOver K E

    -- Σ (σ + σ) = Σσ + Σσ
    sumOver-double : ∀ e ps → sumOver (λ s → signedW e s ⊞ signedW e s) ps ≈ sumW e ps ⊞ sumW e ps
    sumOver-double e []       = ≈-sym {fr 0# ⊞ fr 0#} {fr 0#} (CS.⊞F-zeroʳ K E (fr 0#))
    sumOver-double e (s ∷ ps) =
      ≈-trans {(signedW e s ⊞ signedW e s) ⊞ sumOver G ps} {(signedW e s ⊞ signedW e s) ⊞ (sumW e ps ⊞ sumW e ps)}
        {(signedW e s ⊞ sumW e ps) ⊞ (signedW e s ⊞ sumW e ps)}
        (CP.⊞-congʳ K E {signedW e s ⊞ signedW e s} {sumOver G ps} {sumW e ps ⊞ sumW e ps} (sumOver-double e ps))
        (≈-sym {(signedW e s ⊞ sumW e ps) ⊞ (signedW e s ⊞ sumW e ps)} {(signedW e s ⊞ signedW e s) ⊞ (sumW e ps ⊞ sumW e ps)}
          (ER.doubled K E (signedW e s) (sumW e ps)))
      where G = λ s → signedW e s ⊞ signedW e s

    ----------------------------------------------------------------
    -- Coefficients of all sectors, with and without the rank-1 terms

    module ForWire {rk : List Point → ℕ} {u v : Point} {d : ℕ} (wire : Wire rk u v d)
      (d≢1 : d ≢ 1) (u≢v : u ≢ v) (sites : List Point) (uniq : Unique sites) (mu : u ∈ sites) (mv : v ∈ sites)
      (n : ℕ) (n≢1 : n ≢ 1) where

      private
        ST = sectorTerms rk sites
        ST′ : Vec × Vec → CP.LogSum Frac
        ST′ s = SC.filterD d (ST s)
        module F = WP.WithTotal.Filter K E tl d d≢1 n n≢1
        module Sec = WP.WithTotal.Sector K E tl wire d≢1 u≢v sites uniq mu mv

      coeff-sectors : ∀ ps → coeff n (calibrate (concatMap ST ps)) ≈ coeff n (calibrate (concatMap ST′ ps))
      coeff-sectors []            = ≈-refl {fr 0#}
      coeff-sectors ((A , B) ∷ ps) =
        ≈-trans {coeff n (calibrate (ST s ++ concatMap ST ps))} {coeff n (calibrate (ST s)) ⊞ coeff n (calibrate (concatMap ST ps))}
          {coeff n (calibrate (ST′ s ++ concatMap ST′ ps))}
          (ER.coeff-calibrate-++ K E n (ST s) (concatMap ST ps))
          (≈-trans {coeff n (calibrate (ST s)) ⊞ coeff n (calibrate (concatMap ST ps))}
            {coeff n (calibrate (ST′ s)) ⊞ coeff n (calibrate (concatMap ST′ ps))}
            {coeff n (calibrate (ST′ s ++ concatMap ST′ ps))}
            (⊞-cong {coeff n (calibrate (ST s))} {coeff n (calibrate (ST′ s))}
              {coeff n (calibrate (concatMap ST ps))} {coeff n (calibrate (concatMap ST′ ps))}
              (F.coeff-filter (ST s) (ranks-cut wire (λ z → wt z A B) _⊟_ [] (orderOn (A ⊞v B) sites))) (coeff-sectors ps))
            (≈-sym {coeff n (calibrate (ST′ s ++ concatMap ST′ ps))} {coeff n (calibrate (ST′ s)) ⊞ coeff n (calibrate (concatMap ST′ ps))}
              (ER.coeff-calibrate-++ K E n (ST′ s) (concatMap ST′ ps))))
        where s = A , B

      shapes : ∀ ps → All (λ s → Compat (proj₁ s) (proj₂ s) (u ⊟ v)) ps → All CS′.SP ps → u ⊟ v ≢ 0v →
        All (ER.Shape K E d ST′ (λ s → signedW (u ⊟ v) s ⊞ signedW (u ⊟ v) s)) ps
      shapes []            []         []         nz = []
      shapes ((A , B) ∷ ps) (cp ∷ cps) (sp ∷ sps) nz =
        Sec.sector-shape A B cp (λ z → Q.<⇒≢ sp (sym z)) nz ∷ shapes ps cps sps nz

      -- the coefficient of n in the price, for the pair difference e = u − v
      wire-coeff : ∀ {ℓ} → IsLenK (u ⊟ v) ℓ → (u ⊟ v) ∈ pairDiffs sites → u ⊟ v ≢ 0v →
        coeff n (price rk sites) ≈ pick (d ℕP.≟ n) (fr ℓ) ⊞ fr 0#
      wire-coeff {ℓ} lE mem nz = ≈-trans {coeff n (price rk sites)} {pick dn (quarter T)} {pick dn (fr ℓ) ⊞ fr 0#}
        (≈-trans {coeff n (price rk sites)} {coeff n (calibrate (concatMap ST′ secs))} {pick dn (quarter T)}
          (coeff-sectors secs) (proj₁ (proj₂ pc)))
        (≈-trans {pick dn (quarter T)} {pick dn (fr ℓ)} {pick dn (fr ℓ) ⊞ fr 0#}
          (TS.pick-cong K E dn {quarter T} {fr ℓ} qT)
          (≈-sym {pick dn (fr ℓ) ⊞ fr 0#} {pick dn (fr ℓ)} (CS.⊞F-zeroʳ K E (pick dn (fr ℓ)))))
        where
        e = u ⊟ v
        secs = sectors sites
        dn : Dec (d ≡ n)
        dn = d ℕP.≟ n
        G = λ s → signedW e s ⊞ signedW e s
        pc = ER.pairs-coeff K E d n ST′ G secs
               (shapes secs (CC.sectors-complete sites mem nz) (CA.sectors-strict sites) nz)
        T = proj₁ pc
        hT : T ⊞ T ≈ sumW e secs ⊞ sumW e secs
        hT = ≈-trans {T ⊞ T} {sumOver G secs} {sumW e secs ⊞ sumW e secs} (proj₂ (proj₂ pc)) (sumOver-double e secs)
        wq : quarter (sumW e secs) ≈ fr ℓ
        wq = wire-quarter sites mem nz lE
        qT : quarter T ≈ fr ℓ
        qT = ≈-trans {quarter T} {T3.half K E (fr ℓ ⊞ fr ℓ)} {fr ℓ}
          (T3.half-of K E (quarter T) (fr ℓ ⊞ fr ℓ)
            (≈-trans {quarter T ⊞ quarter T} {quarter (T ⊞ T)} {fr ℓ ⊞ fr ℓ} (TS.quarter-⊞ K E T T)
              (≈-trans {quarter (T ⊞ T)} {quarter (sumW e secs ⊞ sumW e secs)} {fr ℓ ⊞ fr ℓ}
                (CW.quarter-cong K E {T ⊞ T} {sumW e secs ⊞ sumW e secs} hT)
                (≈-trans {quarter (sumW e secs ⊞ sumW e secs)} {quarter (sumW e secs) ⊞ quarter (sumW e secs)} {fr ℓ ⊞ fr ℓ}
                  (≈-sym {quarter (sumW e secs) ⊞ quarter (sumW e secs)} {quarter (sumW e secs ⊞ sumW e secs)}
                    (TS.quarter-⊞ K E (sumW e secs) (sumW e secs)))
                  (⊞-cong {quarter (sumW e secs)} {fr ℓ} {quarter (sumW e secs)} {fr ℓ} wq wq)))))
          (≈-sym {fr ℓ} {T3.half K E (fr ℓ ⊞ fr ℓ)} (T3.half-of K E (fr ℓ) (fr ℓ ⊞ fr ℓ) (≈-refl {fr ℓ ⊞ fr ℓ})))

    ----------------------------------------------------------------
    -- The theorem

    spectator-wire-price : ∀ {rk u v d} → Wire rk u v d → d ≢ 1 → u ≢ v →
      ∀ sites → Unique sites → u ∈ sites → v ∈ sites → ∀ {ℓ} → IsLenK (v ⊟ u) ℓ →
      ∀ n → n ≢ 1 → coeff n (price rk sites) ≈ coeff n ((d , fr ℓ) ∷ [])
    spectator-wire-price {rk} {u} {v} {d} wire d≢1 u≢v sites uniq mu mv {ℓ} lE n n≢1 = go (split-two mu mv u≢v uniq)
      where
      go : Split u v sites → coeff n (price rk sites) ≈ coeff n ((d , fr ℓ) ∷ [])
      go (S₁ , x , S₂ , y , S₃ , eq , _ , _ , _ , inj₁ (refl , refl)) =
        ForWire.wire-coeff wire d≢1 u≢v sites uniq mu mv n n≢1 lE′
          (subst (λ L → (x ⊟ y) ∈ pairDiffs L) (sym eq) (pd-mem S₁ x S₂ y S₃)) (λ z → u≢v (TS.⊟-zero x y z))
        where
        lE′ : IsLenK (x ⊟ y) ℓ
        lE′ = subst (λ z → IsLenK z ℓ) (sym (TS.⊟-flip y x)) (LengthLaws.len-neg lengths lE)
      go (S₁ , x , S₂ , y , S₃ , eq , _ , _ , _ , inj₂ (refl , refl)) =
        ForWire.wire-coeff (wire-sym wire) d≢1 (λ z → u≢v (sym z)) sites uniq mv mu n n≢1 lE
          (subst (λ L → (x ⊟ y) ∈ pairDiffs L) (sym eq) (pd-mem S₁ x S₂ y S₃)) (λ z → u≢v (sym (TS.⊟-zero x y z)))
