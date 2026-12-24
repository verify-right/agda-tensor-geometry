{-# OPTIONS --safe --without-K #-}
-- Rational polygons as polygons over an ordered domain K.
--
-- An embedding ι : ℚ → K (Arithmetic.OrderedDomainLength) acts on vectors
-- entry by entry. It maps an angle-sorted rational polygon
-- (Arithmetic.ProjectionChain) to one over K, edge by edge and vertex by
-- vertex, so the projection identity of Arithmetic.ProjectionChainOver
-- applies to rational polygons and directions in K².
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.OrderedOperations using (standard)

module Arithmetic.ProjectionChainEmbed (K : OrderedDomain) (E : Embedding K) where

import Arithmetic.ProjectionChain as R
open import Arithmetic.ProjectionChainOver K (standard K)
open import Arithmetic.RadicalArchimedean using (module Over)
open import Data.List.Base using ([]; _∷_; map)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.AllPairs.Properties as AllPairs
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Data.Rational.Base as ℚ
open ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open OrderedDomain K
open Embedding E
open Over K E using (ι-neg)
private module L = Lemmas K

ι-pos : ∀ {x} → 0ℚ ℚ.< x → 0# L.< ι x
ι-pos {x} h = subst (_≤ ι x) ι-0 (ι-≤ (Q.<⇒≤ h)) , λ e → Q.<⇒≢ h (sym (ι-inj0 (sym e)))

embedVec : R.Vec → Vec
embedVec (a , b) = ι a , ι b

embedVec-neg : ∀ e → embedVec (R.neg e) ≡ neg (embedVec e)
embedVec-neg (a , b) = cong₂ _,_ (ι-neg a) (ι-neg b)

embedVec-dot : ∀ u e → ι (R.dot u e) ≡ dot (embedVec u) (embedVec e)
embedVec-dot (u₁ , u₂) (e₁ , e₂) = trans (ι-+ _ _) (cong₂ _+_ (ι-* u₁ e₁) (ι-* u₂ e₂))

embedVec-cross : ∀ x y → ι (R.cross x y) ≡ cross (embedVec x) (embedVec y)
embedVec-cross (x₁ , x₂) (y₁ , y₂) =
  trans (ι-+ _ _) (cong₂ _+_ (ι-* x₁ y₂) (trans (ι-neg _) (cong -_ (ι-* x₂ y₁))))

embedVec-sum : ∀ es → vecSum (map embedVec es) ≡ embedVec (R.vecSum es)
embedVec-sum []             = sym (cong₂ _,_ ι-0 ι-0)
embedVec-sum ((a , b) ∷ es) = cong₂ _,_
  (trans (cong (ι a +_) (cong proj₁ (embedVec-sum es))) (sym (ι-+ a _)))
  (trans (cong (ι b +_) (cong proj₂ (embedVec-sum es))) (sym (ι-+ b _)))

embed-upper : ∀ {e} → R.Upper e → Upper (embedVec e)
embed-upper (inj₁ h)       = inj₁ (ι-pos h)
embed-upper (inj₂ (z , h)) = inj₂ (trans (cong ι z) ι-0 , ι-pos h)

embed-sorted : ∀ {x y} → R.Sorted x y → Sorted (embedVec x) (embedVec y)
embed-sorted {x} {y} h =
  L.≤-trans (L.≤-reflexive (sym ι-0)) (L.≤-trans (ι-≤ h) (L.≤-reflexive (embedVec-cross x y)))

embed : R.Polygon → Polygon
embed P = record
  { up        = map embedVec (R.up P)
  ; lo        = map embedVec (R.lo P)
  ; up-upper  = All.map⁺ (All.map (λ {e} → embed-upper {e}) (R.up-upper P))
  ; up-sorted = AllPairs.map⁺ (AllPairs.map (λ {x} {y} → embed-sorted {x} {y}) (R.up-sorted P))
  ; lo-upper  = All.map⁺ (All.map (λ {e} h → subst Upper (embedVec-neg e) (embed-upper h)) (R.lo-upper P))
  ; lo-sorted = AllPairs.map⁺ (AllPairs.map (λ {x} {y} → embed-sorted {x} {y}) (R.lo-sorted P))
  ; closed    = trans (cong vecSum (sym (map-++ embedVec (R.up P) (R.lo P))))
                  (trans (embedVec-sum (R.edges P))
                    (trans (cong embedVec (R.closed P)) (cong₂ _,_ ι-0 ι-0)))
  }

embed-edges : ∀ P → edges (embed P) ≡ map embedVec (R.edges P)
embed-edges P = sym (map-++ embedVec (R.up P) (R.lo P))

embed-vertices : ∀ p es → vertices (embedVec p) (map embedVec es) ≡ map embedVec (R.vertices p es)
embed-vertices p []             = refl
embed-vertices p (e ∷ es) = cong (embedVec p ∷_)
  (trans (cong (λ q → vertices q (map embedVec es)) (sym (cong₂ _,_ (ι-+ _ _) (ι-+ _ _))))
         (embed-vertices _ es))
