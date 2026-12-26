{-# OPTIONS --safe --without-K #-}
-- A formal price records one total weight per rank. Concatenation adds
-- these totals, and calibration divides each total by four.
module Arithmetic.CroftonCalibration where

import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)
open import Relation.Nullary.Decidable using (Dec; yes; no)

module _ (K : OrderedDomain) (E : Embedding K) where
  private
    infix 4 _≈_ _≋_
    infixl 6 _⊞_
    _≈_ = CP._≈_ K E
    _≋_ = TS._≋_ K E
    _⊞_ = CP._⊞_ K E
    coeff = TS.coeff K E
    calibrate = TS.calibrate K E
    quarter = CW.quarter K E
    pick : ∀ {r n : ℕ} → Dec (r ≡ n) → CP.Frac K E → CP.Frac K E
    pick = TS.pick K E

    pick-quarter : ∀ {r n : ℕ} (d : Dec (r ≡ n)) w →
      pick d (quarter w) ≈ quarter (pick d w)
    pick-quarter (yes _) w = CP.≈-refl K E {quarter w}
    pick-quarter (no _)  w = sym (TS.quarter-0 K E)

    transport : ∀ x y a b → x ≈ a → y ≈ b → a ≈ b → x ≈ y
    transport x y a b xa yb ab =
      CP.≈-trans K E {x} {a} {y} xa (CP.≈-trans K E {a} {b} {y} ab (sym yb))

  coeff-calibrate : ∀ n L → coeff n (calibrate L) ≈ quarter (coeff n L)
  coeff-calibrate n [] = sym (TS.quarter-0 K E)
  coeff-calibrate n ((r , w) ∷ L) =
    CP.≈-trans K E {pick d (quarter w) ⊞ coeff n (calibrate L)}
      {quarter (pick d w) ⊞ quarter (coeff n L)} {quarter (pick d w ⊞ coeff n L)}
      (CS.⊞F-cong K E {pick d (quarter w)} {quarter (pick d w)}
        {coeff n (calibrate L)} {quarter (coeff n L)}
        (pick-quarter d w) (coeff-calibrate n L))
      (TS.quarter-⊞ K E (pick d w) (coeff n L))
    where d = r ℕP.≟ n

  coeff-calibrate-cong : ∀ n L L′ → coeff n L ≈ coeff n L′ →
    coeff n (calibrate L) ≈ coeff n (calibrate L′)
  coeff-calibrate-cong n L L′ h =
    transport (coeff n (calibrate L)) (coeff n (calibrate L′))
      (quarter (coeff n L)) (quarter (coeff n L′))
      (coeff-calibrate n L) (coeff-calibrate n L′)
      (CW.quarter-cong K E {coeff n L} {coeff n L′} h)

  coeff-append-cong : ∀ n L L′ R R′ → coeff n L ≈ coeff n L′ → coeff n R ≈ coeff n R′ →
    coeff n (L ++ R) ≈ coeff n (L′ ++ R′)
  coeff-append-cong n L L′ R R′ h k =
    transport (coeff n (L ++ R)) (coeff n (L′ ++ R′))
      (coeff n L ⊞ coeff n R) (coeff n L′ ⊞ coeff n R′)
      (ER.coeff-++ K E n L R) (ER.coeff-++ K E n L′ R′)
      (CS.⊞F-cong K E {coeff n L} {coeff n L′} {coeff n R} {coeff n R′} h k)

  calibrate-cong : ∀ {L L′} → L ≋ L′ → calibrate L ≋ calibrate L′
  calibrate-cong {L} {L′} h n = coeff-calibrate-cong n L L′ (h n)

  append-cong : ∀ {L L′ R R′} → L ≋ L′ → R ≋ R′ → (L ++ R) ≋ (L′ ++ R′)
  append-cong {L} {L′} {R} {R′} h k n = coeff-append-cong n L L′ R R′ (h n) (k n)
