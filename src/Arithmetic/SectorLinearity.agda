{-# OPTIONS --safe --without-K #-}
-- Linearity of the sector weight in the gap.
--
-- For a ray R, φ_d(R) = ι ⟨R × d⟩ / ℓ(R) (Arithmetic.CroftonPrice) is linear in d, since the
-- cross product is bilinear. Hence the sector weight wt d A B = φ_d(A) − φ_d(B)
-- (Arithmetic.CroftonSum) is additive in d, with no sign or compatibility hypothesis:
--
--   Theorem `wt-add`.   wt (d₁ ⊞ d₂) A B ≈ wt d₁ A B ⊞ wt d₂ A B.
--
-- In particular this holds for the Compat edges of one sign in a sector, which is the
-- form needed for the Cauchy width bound (reports/A10-cauchy-blocker.md, item 1).
-- Corollary `sumAdj-add`: the same for sums over lists of sectors.
module Arithmetic.SectorLinearity where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonWeightAlgebra as WA
open import Arithmetic.CroftonSectors renaming (_⊞_ to _⊞v_)
open import Arithmetic.CroftonWeight using (crossℚ)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _-_ to _-ℚ_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open CP.Frac
  Frac = CP.Frac K E
  infix 4 _≈_
  _≈_ = CP._≈_ K E
  _⊞F_ _⊟F_ : Frac → Frac → Frac
  _⊞F_ = CP._⊞_ K E
  _⊟F_ = CP._⊟_ K E
  fr = CP.fr K E

  module WithTotal (tl : ∀ v → Σ Carrier (Lengths.IsLenK K E v)) where
    open CS.WithTotal K E tl using (wt; sumAdj)
    -- φV-add and wt-add are proved in Arithmetic.CroftonWeightAlgebra.
    open WA.WithTotal K E tl public using (φV-add; wt-add)

    -- sums over sector lists are additive in the gap
    sumAdj-add : ∀ d₁ d₂ ps → sumAdj (d₁ ⊞v d₂) ps ≈ sumAdj d₁ ps ⊞F sumAdj d₂ ps
    sumAdj-add d₁ d₂ [] = go
      where
      go : 0# * (1# * 1#) ≡ (0# * 1# + 0# * 1#) * 1#
      go = solve 0 (con (+ 0) :* (con (+ 1) :* con (+ 1)) := (((con (+ 0) :* con (+ 1)) :+ (con (+ 0) :* con (+ 1))) :* con (+ 1))) refl
    sumAdj-add d₁ d₂ ((A , B) ∷ ps) =
      CP.≈-trans K E {wt (d₁ ⊞v d₂) A B ⊞F sumAdj (d₁ ⊞v d₂) ps}
        {(wt d₁ A B ⊞F wt d₂ A B) ⊞F (sumAdj d₁ ps ⊞F sumAdj d₂ ps)}
        {(wt d₁ A B ⊞F sumAdj d₁ ps) ⊞F (wt d₂ A B ⊞F sumAdj d₂ ps)}
        (CS.⊞F-cong K E {wt (d₁ ⊞v d₂) A B} {wt d₁ A B ⊞F wt d₂ A B} {sumAdj (d₁ ⊞v d₂) ps} {sumAdj d₁ ps ⊞F sumAdj d₂ ps}
           (wt-add d₁ d₂ A B) (sumAdj-add d₁ d₂ ps))
        (swap4 (wt d₁ A B) (wt d₂ A B) (sumAdj d₁ ps) (sumAdj d₂ ps))
      where
      swap4 : ∀ x y z w → (x ⊞F y) ⊞F (z ⊞F w) ≈ (x ⊞F z) ⊞F (y ⊞F w)
      swap4 x y z w = go (num x) (num y) (num z) (num w) (den x) (den y) (den z) (den w)
        where
        go : ∀ a b c d p q r s →
          ((a * q + b * p) * (r * s) + (c * s + d * r) * (p * q)) * ((p * r) * (q * s))
          ≡ ((a * r + c * p) * (q * s) + (b * s + d * q) * (p * r)) * ((p * q) * (r * s))
        go = λ a b c d p q r s → solve 8 (λ a b c d p q r s →
          ((((a :* q) :+ (b :* p)) :* (r :* s)) :+ (((c :* s) :+ (d :* r)) :* (p :* q))) :* ((p :* r) :* (q :* s))
          := ((((a :* r) :+ (c :* p)) :* (q :* s)) :+ (((b :* s) :+ (d :* q)) :* (p :* r))) :* ((p :* q) :* (r :* s))) refl a b c d p q r s
