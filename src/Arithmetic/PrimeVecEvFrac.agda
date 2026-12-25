{-# OPTIONS --safe --without-K #-}
-- Evaluation of Crofton prices in prime-exponent vectors.
--
-- Instantiates Arithmetic.PrimeVecEv at the ordered group of fractions over K
-- (Arithmetic.FracOrderedGroup).  `ev` sends a price L : LogSum Frac to the vector
-- Σ c·λ(n); equal prices (L ≋ L′, Arithmetic.CroftonTwoSitePrice) have equal values.
--
-- Because λ(1) = 0, a rank-1 term has value 0.  The coefficient-wise theorems below carry the side
-- condition n ≠ 1 only because the coefficient of rank 1 is not controlled; in the carrier
-- `PrimeVec` that condition disappears:
--
--   spectator-wire-ev :  ev (price rk sites) = ℓ·λ(d)           (d ≠ 1)
--   diagonal-ev       :  ev (price rk sites) = (½ perimeter)·λ(q)
module Arithmetic.PrimeVecEvFrac where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonChains using (last)
open import Arithmetic.CroftonConvexUnimodal using (Convex)
import Arithmetic.CroftonCyclicSum as CY
import Arithmetic.CroftonDiagonalPrice as DP
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (_⊟_)
open import Arithmetic.CroftonSpectatorSector using (Wire)
open import Arithmetic.CroftonSpectatorSplit {Point} using (Unique)
import Arithmetic.CroftonSpectatorWireTheorem as SW
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.FracOrderedGroup using (fracOrdered)
open import Arithmetic.OrderedAbGroup using (OrderedAbGroup)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVec as PV
import Arithmetic.PrimeVecEv as Ev
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong₂; subst₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier)
  open Lengths K E using (IsLenK)
  private
    G : OrderedAbGroup
    G = fracOrdered K E
    module V = PV G
    module X = Ev G
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    _≈_ = CP._≈_ K E

  -- values are vectors N → Frac, compared pointwise up to ≈
  Vec = V.Vec
  _≐_ = V._≐_

  ev : List (ℕ × Frac) → Vec
  ev = X.ev

  -- c·λ(n)
  lam : Frac → ℕ → Vec
  lam = V.lam

  private
    -- Arithmetic.PrimeVecEv.coeff agrees with Arithmetic.CroftonTwoSitePrice.coeff
    pick≡ : ∀ {r n : ℕ} (d : Dec (r ≡ n)) w → TS.pick K E d w ≡ X.pickd d w
    pick≡ (yes _) w = refl
    pick≡ (no _) w = refl

    coeff≡ : ∀ n L → TS.coeff K E n L ≡ X.coeff n L
    coeff≡ n [] = refl
    coeff≡ n ((r , w) ∷ L) = cong₂ (CP._⊞_ K E) (pick≡ (r NP.≟ n) w) (coeff≡ n L)

  private
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}

    coeff-≈ : ∀ {L L′ : List (ℕ × Frac)} n → TS.coeff K E n L ≈ TS.coeff K E n L′ → X.coeff n L ≈ X.coeff n L′
    coeff-≈ {L} {L′} n = subst₂ _≈_ (coeff≡ n L) (coeff≡ n L′)

  -- ev depends only on the coefficients of ranks n ≠ 1
  ev-≋₁ : ∀ {L L′} → (∀ n → n ≢ 1 → TS.coeff K E n L ≈ TS.coeff K E n L′) → ev L ≐ ev L′
  ev-≋₁ {L} {L′} h = X.ev-≋₁ {L} {L′} (λ n ne → coeff-≈ {L} {L′} n (h n ne))

  -- equal prices have equal values
  ev-≋ : ∀ {L L′} → TS._≋_ K E L L′ → ev L ≐ ev L′
  ev-≋ {L} {L′} h = ev-≋₁ {L} {L′} (λ n _ → h n)

  -- a price whose coefficients of rank ≠ 1 are those of one term has that term's value
  ev-≋₁-singleton : ∀ {L} n c → (∀ m → m ≢ 1 → TS.coeff K E m L ≈ TS.coeff K E m ((n , c) ∷ [])) → ev L ≐ lam c n
  ev-≋₁-singleton {L} n c h p =
    ≈-trans {X.ev L p} {X.ev ((n , c) ∷ []) p} {V.lam c n p}
      (ev-≋₁ {L} {(n , c) ∷ []} h p) (X.ev-singleton n c p)

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    private
      module SWT = SW.WithTotal K E tl
      module DPT = DP.WithTotal K E tl
    open TS.WithTotal K E tl using (price)

    -- Spectator wire (Arithmetic.CroftonSpectatorWireTheorem.spectator-wire-price): the
    -- price evaluates to ℓ·λ(d).  Rank-1 terms vanish, so d ≠ 1 is the only side condition.
    spectator-wire-ev : ∀ {rk u v d} → Wire rk u v d → d ≢ 1 → u ≢ v →
      ∀ sites → Unique sites → u ∈ sites → v ∈ sites → ∀ {ℓ} → IsLenK (v ⊟ u) ℓ →
      ev (price rk sites) ≐ lam (fr ℓ) d
    spectator-wire-ev {rk} {u} {v} {d} wire d≢1 u≢v sites uniq mu mv {ℓ} lE =
      ev-≋₁-singleton {price rk sites} d (fr ℓ) (SWT.spectator-wire-price wire d≢1 u≢v sites uniq mu mv lE)

    -- Diagonal price (Arithmetic.CroftonDiagonalPrice.diagonal-price): q·(half perimeter).
    diagonal-ev : ∀ rk q x y ys → (u : Unique (x ∷ y ∷ ys)) → (cv : Convex (x ∷ y ∷ ys)) →
      (R : ER.EqRank rk q (_∈ (x ∷ y ∷ ys))) →
      ev (price rk (x ∷ y ∷ ys)) ≐ lam (T3.half K E (CY.closed K E DPT.Φ (x ∷ y ∷ ys))) q
    diagonal-ev rk q x y ys u cv R p =
      ≈-trans {X.ev (price rk (x ∷ y ∷ ys)) p} {X.ev ((q , T3.half K E (CY.closed K E DPT.Φ (x ∷ y ∷ ys))) ∷ []) p}
        {V.lam (T3.half K E (CY.closed K E DPT.Φ (x ∷ y ∷ ys))) q p}
        (ev-≋ {price rk (x ∷ y ∷ ys)} {(q , T3.half K E (CY.closed K E DPT.Φ (x ∷ y ∷ ys))) ∷ []} (DPT.diagonal-price rk q x y ys u cv R) p)
        (X.ev-singleton q _ p)
