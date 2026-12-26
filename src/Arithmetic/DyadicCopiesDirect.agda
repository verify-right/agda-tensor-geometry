{-# OPTIONS --safe --without-K #-}
-- Copies distribute over a direct sum, up to a selector restriction.
--
-- For tensors S, T and every m,
--
--     m copies of (S ⊕ T)  ⪰  (m copies of S) ⊕ (m copies of T),
--
-- by a restriction whose maps have entries 0 and 1 (`SelRestricts`, hence height 0).  The proof is an
-- induction on m.  One step interchanges the middle summands of a four-fold sum,
--
--     (A ⊕ B) ⊕ (C ⊕ D)  ⪰  (A ⊕ C) ⊕ (B ⊕ D)      (`SelRestricts-interchange`),
--
-- which is derived from the associativity and commutativity selectors of `Arithmetic.DyadicRestrictionAssoc`
-- and `Arithmetic.DyadicRestrictionDirectLemmas`.  Leg sizes of the intermediate sums are produced by `zg`
-- from the proof `Same` that two shapes have equal length.  This is the block regrouping used when a
-- word-indexed family of approximations is added up in Lemma 5.2 of "Arithmetic tensor geometry"
-- (OpenAI, Dec. 2026).
module Arithmetic.DyadicCopiesDirect where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionRefl using (act-zero)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts-refl; SelRestricts-trans; SelRestricts-direct; SelMaps; Sel-Zm)
import Arithmetic.DyadicRestrictionCoc as Coc
open import Arithmetic.DyadicRestrictionAssoc using (SelRestricts-assoc)
open import Arithmetic.DyadicRestrictionDirectLemmas using (SelRestricts-assoc-rev; SelRestricts-direct-comm)
open import Matrix.DirectSum QP.+-*-commutativeRing using (Zm)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)

private variable
  ds es fs gs cs ps : Shape

------------------------------------------------------------------------
-- Shapes of equal length and the zip that adds them leg by leg

data Same : Shape → Shape → Set where
  nil  : Same [] []
  cons : ∀ {d e ds es} → Same ds es → Same (d ∷ ds) (e ∷ es)

same-refl : ∀ ds → Same ds ds
same-refl []       = nil
same-refl (d ∷ ds) = cons (same-refl ds)

same-sym : Same ds es → Same es ds
same-sym nil      = nil
same-sym (cons s) = cons (same-sym s)

same-trans : Same ds es → Same es fs → Same ds fs
same-trans nil      nil      = nil
same-trans (cons s) (cons t) = cons (same-trans s t)

sameL : Zip _+ₙ_ ds es fs → Same ds es
sameL end     = nil
sameL (leg z) = cons (sameL z)

sameF : Zip _+ₙ_ ds es fs → Same fs ds
sameF end     = nil
sameF (leg z) = cons (sameF z)

same-map : ∀ f → Same ds es → Same (map f ds) (map f es)
same-map f nil      = nil
same-map f (cons s) = cons (same-map f s)

same-map-id : ∀ f ds → Same ds (map f ds)
same-map-id f []       = nil
same-map-id f (d ∷ ds) = cons (same-map-id f ds)

-- The leg sizes d + e, and the zip with these sizes.
zgS : Same ds es → Shape
zgS nil                  = []
zgS (cons {d} {e} s) = (d +ₙ e) ∷ zgS s

zg : (s : Same ds es) → Zip _+ₙ_ ds es (zgS s)
zg nil      = end
zg (cons s) = leg (zg s)

same-zgS : (s : Same ds es) → Same ds (zgS s)
same-zgS nil      = nil
same-zgS (cons s) = cons (same-zgS s)

------------------------------------------------------------------------
-- Interchange of the middle summands

-- Same-ness relative to the pivot `ds`.
private
  sm : ∀ {a x y : Shape} → Same a x → Same a y → Same x y
  sm px py = same-trans (same-sym px) py

  pz : ∀ {a x y : Shape} → Same a x → (s : Same x y) → Same a (zgS s)
  pz px s = same-trans px (same-zgS s)

SelRestricts-interchange :
  ∀ {is js ks hs} {A : Tensor ds} {B : Tensor es} {C : Tensor cs} {D : Tensor ps}
  (zAB : Zip _+ₙ_ ds es fs) (zCD : Zip _+ₙ_ cs ps gs) (zL : Zip _+ₙ_ fs gs hs)
  (zAC : Zip _+ₙ_ ds cs is) (zBD : Zip _+ₙ_ es ps js) (zR : Zip _+ₙ_ is js ks) →
  SelRestricts (direct zL (direct zAB A B) (direct zCD C D)) (direct zR (direct zAC A C) (direct zBD B D))
SelRestricts-interchange {A = A} {B} {C} {D} zAB zCD zL zAC zBD zR =
  SelRestricts-trans (SelRestricts-assoc-rev zAB zL w₁ w₂ A B X)
  (SelRestricts-trans (SelRestricts-direct w₂ v₂ (SelRestricts-refl A) inner)
    (SelRestricts-assoc zAC zR v₁ v₂ A C (direct zBD B D)))
  where
  X = direct zCD C D
  pe = sameL zAB
  pc = sameL zAC
  pp = same-trans pc (sameL zCD)
  pg = same-trans pc (same-sym (sameF zCD))
  pj = same-trans pe (same-sym (sameF zBD))
  w₁ = zg (sm pe pg)
  w₂ = zg (pz pe (sm pe pg))
  y₁ = zg (sm pe pc)
  y₂ = zg (sm (pz pe (sm pe pc)) pp)
  y₁′ = zg (sm pc pe)
  y₂′ = zg (sm (pz pc (sm pc pe)) pp)
  v₁ = zg (sm pc pj)
  v₂ = zg (pz pc (sm pc pj))
  inner = SelRestricts-trans (SelRestricts-assoc y₁ y₂ zCD w₁ B C D)
          (SelRestricts-trans (SelRestricts-direct y₂ y₂′ (SelRestricts-direct-comm y₁ y₁′ B C) (SelRestricts-refl D))
            (SelRestricts-assoc-rev y₁′ y₂′ zBD v₁ C B D))

------------------------------------------------------------------------
-- m copies of a direct sum

zmaps : Same es ds → Maps es ds
zmaps nil      = []
zmaps (cons s) = Zm ∷ zmaps s

SelMaps-zmaps : (s : Same es ds) → SelMaps (zmaps s)
SelMaps-zmaps nil      = Coc.[]
SelMaps-zmaps (cons s) = Sel-Zm Coc.∷ SelMaps-zmaps s

-- (The base case m = 0 compares two zero tensors, using zero maps.)
copies-direct : ∀ m (z : Zip _+ₙ_ ds es fs) (S : Tensor ds) (T : Tensor es) →
  SelRestricts (copies m (direct z S T))
               (direct (zg (same-map (m ×ₙ_) (sameL z))) (copies m S) (copies m T))
copies-direct {ds = ds} {es = es} {fs = fs} zero z S T = restricts (zmaps sh) wit , SelMaps-zmaps sh
  where
  zt = zg (same-map (zero ×ₙ_) (sameL z))
  sh = same-trans (same-sym (same-zgS (same-map (zero ×ₙ_) (sameL z))))
         (same-trans (same-sym (same-map-id (zero ×ₙ_) ds))
           (same-trans (same-sym (sameF z)) (same-map-id (zero ×ₙ_) fs)))
  wit : ∀ x → _ ≡ _
  wit x = trans (act-zero (zmaps sh) x)
    (sym (trans (cong₂ ℚ._+_ (act-zero (left zt) x) (act-zero (right zt) x)) (QP.+-identityˡ 0ℚ)))
copies-direct {ds = ds} {es = es} {fs = fs} (suc m) z S T =
  SelRestricts-trans (SelRestricts-direct (zipSuc fs m) zL (SelRestricts-refl (direct z S T)) (copies-direct m z S T))
    (SelRestricts-interchange z zt zL (zipSuc ds m) (zipSuc es m) (zg (same-map (suc m ×ₙ_) (sameL z))))
  where
  s = same-map (m ×ₙ_) (sameL z)
  zt = zg s
  zL = zg (same-trans (sameF z) (same-trans (same-map-id (m ×ₙ_) ds) (same-zgS s)))
