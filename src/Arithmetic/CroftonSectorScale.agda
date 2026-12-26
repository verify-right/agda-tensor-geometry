{-# OPTIONS --safe --without-K #-}

-- Scaling the two boundaries independently moves the interior test
-- direction within the same sector. The sorted sites and each cut
-- weight are therefore unchanged.
module Arithmetic.CroftonSectorScale where

open import Arithmetic.ConvexSplit using (Point; scale)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
open import Arithmetic.CroftonRefine using (Inside; SiteCompat; order-inherited)
open import Arithmetic.CroftonSectorAlignment using (SameRay; SameSector)
open import Arithmetic.CroftonSectors using (_⊞_; _⊟_; orderOn)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSite as Two
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.List.Base using ([]; _∷_; _++_)
import Data.Nat.Properties as N
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base using (0ℚ; _<_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no)

same-inside : ∀ {s t} → SameSector s t → Inside s t
same-inside {a , b} {x , y} ((c , p , e) , (d , q , f)) =
  c , d , p , q , cong₂ _⊞_ (sym e) (sym f)

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open CR.WithTotal K E tl using (mkRay; φV; φV-ray)
  open Two.WithTotal K E tl using (φV-scale)
  open CS.WithTotal K E tl using (wt)
  open TS.WithTotal K E tl using (sectorTerms)
  private
    _≈_ = CP._≈_ K E
    _≋_ = TS._≋_ K E
    coeff = TS.coeff K E
    infix 4 _≈_ _≋_

  private
    scale-value : ∀ g a c → 0ℚ < c → Dec (a ≡ CR.zeroP) → φV g a ≈ φV g (scale c a)
    scale-value g .CR.zeroP c p (yes refl) = subst (λ v → φV g CR.zeroP ≈ φV g v)
      (sym (cong₂ _,_ (Q.*-zeroʳ c) (Q.*-zeroʳ c))) (CP.≈-refl K E {φV g CR.zeroP})
    scale-value g a c p (no nz) = CP.≈-trans K E {φV g a} {CP.φ K E g R} {φV g (scale c a)}
      (φV-ray g R) (CP.≈-sym K E {φV g (scale c a)} {CP.φ K E g R} (φV-scale g R c p))
      where R = mkRay a nz

  φ-same : ∀ g a x → SameRay a x → φV g a ≈ φV g x
  φ-same g a .(scale c a) (c , p , refl) = scale-value g a c p (CR.isZero? a)

  weight-same : ∀ g a b x y → SameSector (a , b) (x , y) → wt g a b ≈ wt g x y
  weight-same g a b x y (ax , by) =
    CP.⊟-cong K E {φV g a} {φV g x} {φV g b} {φV g y}
      (φ-same g a x ax) (φ-same g b y by)

  cut-cong : ∀ rk w v → (∀ g → w g ≈ v g) → ∀ pre L →
    CP.cutTerms rk w _⊟_ pre L ≋ CP.cutTerms rk v _⊟_ pre L
  cut-cong rk w v eq pre [] n = refl
  cut-cong rk w v eq pre (p ∷ []) n = refl
  cut-cong rk w v eq pre (p ∷ q ∷ ps) n =
    CS.⊞F-cong K E {TS.pick K E d (w g)} {TS.pick K E d (v g)}
      {coeff n (tail w)} {coeff n (tail v)}
      (TS.pick-cong K E d {w g} {v g} (eq g))
      (cut-cong rk w v eq next (q ∷ ps) n)
    where
    g = q ⊟ p
    next = pre ++ p ∷ []
    d = rk next N.≟ n
    tail : (Point → CP.Frac K E) → CP.LogSum (CP.Frac K E)
    tail f = CP.cutTerms rk f _⊟_ next (q ∷ ps)

  sector-scale : ∀ rk sites s t → SiteCompat sites s → SameSector s t →
    sectorTerms rk sites s ≋ sectorTerms rk sites t
  sector-scale rk sites s@(a , b) t@(x , y) cp st =
    subst (λ L → sectorTerms rk sites s ≋ CP.cutTerms rk (λ g → wt g x y) _⊟_ [] L)
      (sym (order-inherited sites s t cp (same-inside {s} {t} st)))
      (cut-cong rk (λ g → wt g a b) (λ g → wt g x y)
        (λ g → weight-same g a b x y st) [] (orderOn (a ⊞ b) sites))
