{-# OPTIONS --safe --without-K #-}
-- (X ⊗ X′)ⁿ and Xⁿ ⊗ X′ⁿ are related by restrictions with selector maps, hence of height 0.
--
-- On one leg, Fin ((d·e)ⁿ) and Fin (dⁿ·eⁿ) correspond by the bijection `ψ` (and its inverse `ψ⁻¹`) defined by
-- recursion on n from (d·e)^(n+1) = (d·e)·(d·e)ⁿ and dⁿ⁺¹·eⁿ⁺¹ = (d·dⁿ)·(e·eⁿ). Legwise, it is an index
-- permutation `gmap`, and
--     power (kron z X X′) n (gmap x) ≡ kron (powZip z n) (power X n) (power X′ n) x      (power-kron-law)
-- by induction on n from `power-step`. The permutation is a family of total partial maps, so `act-sel` applies.
--
-- Proved, as `SelRestricts` (so `HtRestricts 0`): `power-kron-sel`, (X⊗X′)ⁿ ⪰ Xⁿ⊗X′ⁿ, and `kron-power-sel`,
-- Xⁿ⊗X′ⁿ ⪰ (X⊗X′)ⁿ.
module Arithmetic.DyadicRestrictionPowerKron where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (just; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; remQuot; combine)
import Data.Fin.Base as F
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; power-step; unpair; module Ops)
open Ops CS using (kron; power)
open import Algebra.Properties.CommutativeSemigroup (CommutativeSemiring.*-commutativeSemigroup CS) using (medial)

private variable
  ds es fs : Shape

------------------------------------------------------------------------
-- One leg

uv : ∀ d e n → Fin (d ^ suc n ×ₙ e ^ suc n) → Fin (d ^ suc n) × Fin (e ^ suc n)
uv d e n x = remQuot {d ^ suc n} (e ^ suc n) x

ip : ∀ d e n → Fin (d ^ suc n ×ₙ e ^ suc n) → Fin d × Fin (d ^ n)
ip d e n x = remQuot {d} (d ^ n) (proj₁ (uv d e n x))

jq : ∀ d e n → Fin (d ^ suc n ×ₙ e ^ suc n) → Fin e × Fin (e ^ n)
jq d e n x = remQuot {e} (e ^ n) (proj₂ (uv d e n x))

ψ′ : ∀ d e n → Fin d × Fin (d ^ n) → Fin e × Fin (e ^ n) → (Fin (d ^ n ×ₙ e ^ n) → Fin ((d ×ₙ e) ^ n)) → Fin ((d ×ₙ e) ^ suc n)
ψ′ d e n (i , p) (j , q) ψₙ = combine (combine i j) (ψₙ (combine p q))

ψ : ∀ d e n → Fin (d ^ n ×ₙ e ^ n) → Fin ((d ×ₙ e) ^ n)
ψ d e zero    x = F.zero
ψ d e (suc n) x = ψ′ d e n (ip d e n x) (jq d e n x) (ψ d e n)

-- The inverse.
ψ⁻¹ : ∀ d e n → Fin ((d ×ₙ e) ^ n) → Fin (d ^ n ×ₙ e ^ n)
ψ⁻¹ d e zero    y = F.zero
ψ⁻¹ d e (suc n) y = combine (combine (proj₁ ie) (proj₁ pq)) (combine (proj₂ ie) (proj₂ pq))
  where
  rq = remQuot {d ×ₙ e} ((d ×ₙ e) ^ n) y
  ie = remQuot {d} e (proj₁ rq)
  pq = remQuot {d ^ n} (e ^ n) (ψ⁻¹ d e n (proj₂ rq))

ψ-combine : ∀ d e n (i : Fin d) (p : Fin (d ^ n)) (j : Fin e) (q : Fin (e ^ n)) →
  ψ d e (suc n) (combine (combine i p) (combine j q)) ≡ combine (combine i j) (ψ d e n (combine p q))
ψ-combine d e n i p j q = cong₂ (λ s t → ψ′ d e n s t (ψ d e n)) ip≡ jq≡
  where
  uv≡ = remQuot-combine {k = e ^ suc n} (combine i p) (combine j q)
  ip≡ : ip d e n (combine (combine i p) (combine j q)) ≡ (i , p)
  ip≡ = trans (cong (λ t → remQuot {d} (d ^ n) (proj₁ t)) uv≡) (remQuot-combine {k = d ^ n} i p)
  jq≡ : jq d e n (combine (combine i p) (combine j q)) ≡ (j , q)
  jq≡ = trans (cong (λ t → remQuot {e} (e ^ n) (proj₂ t)) uv≡) (remQuot-combine {k = e ^ n} j q)

ψ-ψ⁻¹ : ∀ d e n (y : Fin ((d ×ₙ e) ^ n)) → ψ d e n (ψ⁻¹ d e n y) ≡ y
ψ-ψ⁻¹ d e zero    F.zero = refl
ψ-ψ⁻¹ d e (suc n) y =
  trans (ψ-combine d e n (proj₁ ie) (proj₁ pq) (proj₂ ie) (proj₂ pq))
  (trans (cong₂ combine (combine-remQuot {d} e (proj₁ rq))
            (trans (cong (ψ d e n) (combine-remQuot {d ^ n} (e ^ n) (ψ⁻¹ d e n (proj₂ rq)))) (ψ-ψ⁻¹ d e n (proj₂ rq))))
         (combine-remQuot {d ×ₙ e} ((d ×ₙ e) ^ n) y))
  where
  rq = remQuot {d ×ₙ e} ((d ×ₙ e) ^ n) y
  ie = remQuot {d} e (proj₁ rq)
  pq = remQuot {d ^ n} (e ^ n) (ψ⁻¹ d e n (proj₂ rq))

-- Shapes
mulShape : Zip _×ₙ_ ds es fs → ℕ → Shape
mulShape end       n = []
mulShape (leg {d} {e} z) n = (d ^ n ×ₙ e ^ n) ∷ mulShape z n

powZip : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Zip _×ₙ_ (map (_^ n) ds) (map (_^ n) es) (mulShape z n)
powZip end       n = end
powZip (leg z) n = leg (powZip z n)

gmap : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Index (mulShape z n) → Index (map (_^ n) fs)
gmap end       n tt       = tt
gmap (leg {d} {e} z) n (y , ys) = ψ d e n y , gmap z n ys

pairIdx : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Index (map (_^ n) ds) → Index (map (_^ n) es) → Index (mulShape z n)
pairIdx end       n tt       tt       = tt
pairIdx (leg z) n (a , as) (b , bs) = combine a b , pairIdx z n as bs

zipIdx : Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
zipIdx end       tt       tt       = tt
zipIdx (leg z) (a , as) (b , bs) = combine a b , zipIdx z as bs

------------------------------------------------------------------------
-- Index lemmas

unpair-pair : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (a : Index (map (_^ n) ds)) (b : Index (map (_^ n) es)) →
  unpair (powZip z n) (pairIdx z n a b) ≡ (a , b)
unpair-pair end       n tt       tt       = refl
unpair-pair (leg {d} {e} z) n (a , as) (b , bs) =
  cong₂ _,_ (cong₂ _,_ (cong proj₁ (remQuot-combine {k = e ^ n} a b)) (cong proj₁ ih))
            (cong₂ _,_ (cong proj₂ (remQuot-combine {k = e ^ n} a b)) (cong proj₂ ih))
  where ih = unpair-pair z n as bs

unpair-zip : (z : Zip _×ₙ_ ds es fs) (a : Index ds) (b : Index es) → unpair z (zipIdx z a b) ≡ (a , b)
unpair-zip end       tt       tt       = refl
unpair-zip (leg {d} {e} z) (a , as) (b , bs) =
  cong₂ _,_ (cong₂ _,_ (cong proj₁ (remQuot-combine {k = e} a b)) (cong proj₁ ih))
            (cong₂ _,_ (cong proj₂ (remQuot-combine {k = e} a b)) (cong proj₂ ih))
  where ih = unpair-zip z as bs

-- One step of the power, seen through the permutation.
step-gmap : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (x : Index (mulShape z (suc n))) →
  unpair (power-step fs n) (gmap z (suc n) x) ≡
  ( zipIdx z (proj₁ (unpair (power-step ds n) (proj₁ (unpair (powZip z (suc n)) x))))
             (proj₁ (unpair (power-step es n) (proj₂ (unpair (powZip z (suc n)) x))))
  , gmap z n (pairIdx z n (proj₂ (unpair (power-step ds n) (proj₁ (unpair (powZip z (suc n)) x))))
                          (proj₂ (unpair (power-step es n) (proj₂ (unpair (powZip z (suc n)) x))))) )
step-gmap end       n tt       = refl
step-gmap (leg {d} {e} z) n (y , ys) =
  cong₂ _,_ (cong₂ _,_ (cong proj₁ rc) (cong proj₁ ih))
            (cong₂ _,_ (cong proj₂ rc) (cong proj₂ ih))
  where
  ih = step-gmap z n ys
  rc = remQuot-combine {k = (d ×ₙ e) ^ n} (combine (proj₁ (ip d e n y)) (proj₁ (jq d e n y)))
         (ψ d e n (combine (proj₂ (ip d e n y)) (proj₂ (jq d e n y))))

------------------------------------------------------------------------
-- The power law

power-kron-law : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (X : Tensor ds) (X′ : Tensor es) (x : Index (mulShape z n)) →
  power (kron z X X′) n (gmap z n x) ≡ kron (powZip z n) (power X n) (power X′ n) x
power-kron-law z zero X X′ x = sym (QP.*-identityˡ _)
power-kron-law {ds} {es} {fs} z (suc n) X X′ x =
  trans (cong (λ q → kron z X X′ (proj₁ q) ℚ.* power (kron z X X′) n (proj₂ q)) (step-gmap z n x))
  (trans (cong₂ ℚ._*_ (cong (λ q → X (proj₁ q) ℚ.* X′ (proj₂ q)) (unpair-zip z a b))
                     (trans (power-kron-law z n X X′ (pairIdx z n a₂ b₂))
                            (cong (λ q → power X n (proj₁ q) ℚ.* power X′ n (proj₂ q)) (unpair-pair z n a₂ b₂))))
  (medial (X a) (X′ b) (power X n a₂) (power X′ n b₂)))
  where
  su = unpair (power-step ds n) (proj₁ (unpair (powZip z (suc n)) x))
  sv = unpair (power-step es n) (proj₂ (unpair (powZip z (suc n)) x))
  a = proj₁ su
  a₂ = proj₂ su
  b = proj₁ sv
  b₂ = proj₂ sv

------------------------------------------------------------------------
-- Direction 1: (X ⊗ X′)ⁿ ⪰ Xⁿ ⊗ X′ⁿ

pfOf : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Pf (mulShape z n) (map (_^ n) fs)
pfOf end       n = []
pfOf (leg {d} {e} z) n = (λ y → just (ψ d e n y)) ∷ pfOf z n

gapp-pf : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (x : Index (mulShape z n)) → gapp (pfOf z n) x ≡ just (gmap z n x)
gapp-pf end       n tt       = refl
gapp-pf (leg z) n (y , ys) = cong (consM (just _)) (gapp-pf z n ys)

power-kron-sel : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (X : Tensor ds) (X′ : Tensor es) →
  SelRestricts (power (kron z X X′) n) (kron (powZip z n) (power X n) (power X′ n))
power-kron-sel z n X X′ =
  restricts (selMaps (pfOf z n)) wit , SelMaps-selMaps (pfOf z n)
  where
  wit : act (selMaps (pfOf z n)) (power (kron z X X′) n) ≈ᵗ kron (powZip z n) (power X n) (power X′ n)
  wit x = trans (act-sel (pfOf z n) _ x)
          (trans (cong (maybe′ (power (kron z X X′) n) 0ℚ) (gapp-pf z n x)) (power-kron-law z n X X′ x))

------------------------------------------------------------------------
-- Direction 2: Xⁿ ⊗ X′ⁿ ⪰ (X ⊗ X′)ⁿ

hmap : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Index (map (_^ n) fs) → Index (mulShape z n)
hmap end       n tt       = tt
hmap (leg {d} {e} z) n (y , ys) = ψ⁻¹ d e n y , hmap z n ys

gmap-hmap : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (y : Index (map (_^ n) fs)) → gmap z n (hmap z n y) ≡ y
gmap-hmap end       n tt       = refl
gmap-hmap (leg {d} {e} z) n (y , ys) = cong₂ _,_ (ψ-ψ⁻¹ d e n y) (gmap-hmap z n ys)

pfOf⁻ : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Pf (map (_^ n) fs) (mulShape z n)
pfOf⁻ end       n = []
pfOf⁻ (leg {d} {e} z) n = (λ y → just (ψ⁻¹ d e n y)) ∷ pfOf⁻ z n

gapp-pf⁻ : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (y : Index (map (_^ n) fs)) → gapp (pfOf⁻ z n) y ≡ just (hmap z n y)
gapp-pf⁻ end       n tt       = refl
gapp-pf⁻ (leg z) n (y , ys) = cong (consM (just _)) (gapp-pf⁻ z n ys)

kron-power-sel : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (X : Tensor ds) (X′ : Tensor es) →
  SelRestricts (kron (powZip z n) (power X n) (power X′ n)) (power (kron z X X′) n)
kron-power-sel z n X X′ =
  restricts (selMaps (pfOf⁻ z n)) wit , SelMaps-selMaps (pfOf⁻ z n)
  where
  wit : act (selMaps (pfOf⁻ z n)) (kron (powZip z n) (power X n) (power X′ n)) ≈ᵗ power (kron z X X′) n
  wit y = trans (act-sel (pfOf⁻ z n) _ y)
          (trans (cong (maybe′ (kron (powZip z n) (power X n) (power X′ n)) 0ℚ) (gapp-pf⁻ z n y))
          (trans (sym (power-kron-law z n X X′ (hmap z n y)))
                 (cong (power (kron z X X′) n) (gmap-hmap z n y))))
