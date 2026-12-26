{-# OPTIONS --safe --without-K #-}
-- Compatibility of selector restrictions with the Kronecker product:
--     SelRestricts P Q  →  SelRestricts (kron z X P) (kron z′ X Q)        (`SelRestricts-kron-right`)
-- A selector restriction is a family of partial index maps (`selPf`); on the product it acts by
--     (a , b)  ↦  map (combine a) (g b)     (`pfKron`)
-- and the entry of `kron z X P` at the image is `X a · P b′`.
module Arithmetic.DyadicRestrictionPowerDirect2 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionPowerDirect using (consM-map; kron-rc; rc-unpair; maybe-map-mul)
open import Arithmetic.DyadicRestrictionCopiesKron using (rc)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; module Ops)
open Ops CS using (kron)
import Matrix.Base (CommutativeSemiring.semiring CS) as MB

------------------------------------------------------------------------
-- A selector family is a family of partial index maps

selPf : ∀ {es ds} {As : Maps es ds} → SelMaps As → Pf es ds
selPf []       = []
selPf (s ∷ ss) = (λ j → proj₁ (s j)) ∷ selPf ss

selPf≋ : ∀ {es ds} {As : Maps es ds} (s : SelMaps As) → As ≋ᵐ selMaps (selPf s)
selPf≋ []       = []
selPf≋ (s ∷ ss) = (λ j l → proj₂ (s j) l) ∷ selPf≋ ss

-- Entries of the restricted tensor.
sel-entry : ∀ {ds es} {P : Tensor ds} {Q : Tensor es} (r : SelRestricts P Q) (y : Index es) →
  Q y ≡ maybe′ P 0ℚ (gapp (selPf (proj₂ r)) y)
sel-entry (restricts As p , s) y =
  trans (sym (p y)) (trans (act-cong (selPf≋ s) (λ _ → refl) y) (act-sel (selPf s) _ y))

------------------------------------------------------------------------
-- The Kronecker product with a fixed factor

-- One leg: (a , b) ↦ map (combine a) (g b).
gk : ∀ d e e′ → (Fin e′ → Maybe (Fin e)) → Fin (d ×ₙ e′) → Maybe (Fin (d ×ₙ e))
gk d e e′ g x = M.map (combine (proj₁ (remQuot {d} e′ x))) (g (proj₂ (remQuot {d} e′ x)))

pfKron : ∀ {ds es es′ fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ ds es′ fs′ → Pf es′ es → Pf fs′ fs
pfKron end end [] = []
pfKron (leg {d} {e} z) (leg {e = e′} z′) (g ∷ gs) = gk d e e′ g ∷ pfKron z z′ gs

gapp-pfKron : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds es′ fs′) (gs : Pf es′ es)
  (s : Index ds) (t : Index es′) → gapp (pfKron z z′ gs) (rc z′ s t) ≡ M.map (rc z s) (gapp gs t)
gapp-pfKron end end [] tt tt = refl
gapp-pfKron (leg {d} {e} z) (leg {e = e′} z′) (g ∷ gs) (a , ss) (b , ts) =
  trans (cong₂ consM
          (cong (λ r → M.map (combine (proj₁ r)) (g (proj₂ r))) (FP.remQuot-combine {d} {e′} a b))
          (gapp-pfKron z z′ gs ss ts))
        (consM-map (combine a) (rc z ss) (g b) (gapp gs ts))

maybe-map-mul-left : ∀ {A B : Set} (F : B → ℚ) (g : A → B) (h : A → ℚ) (w : ℚ) → (∀ u → F (g u) ≡ w ℚ.* h u) →
  (m : Maybe A) → maybe′ F 0ℚ (M.map g m) ≡ w ℚ.* maybe′ h 0ℚ m
maybe-map-mul-left F g h w e (just u) = e u
maybe-map-mul-left F g h w e nothing  = sym (QP.*-zeroʳ w)

SelRestricts-kron-right : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds es′ fs′)
  (X : Tensor ds) {P : Tensor es} {Q : Tensor es′} → SelRestricts P Q → SelRestricts (kron z X P) (kron z′ X Q)
SelRestricts-kron-right z z′ X {P} {Q} r =
  restricts (selMaps (pfKron z z′ gs)) wit , SelMaps-selMaps (pfKron z z′ gs)
  where
  gs = selPf (proj₂ r)
  at : ∀ (s : Index _) (t : Index _) →
    kron z′ X Q (rc z′ s t) ≡ maybe′ (kron z X P) 0ℚ (gapp (pfKron z z′ gs) (rc z′ s t))
  at s t = trans (kron-rc z′ X Q s t)
           (trans (cong (X s ℚ.*_) (sel-entry r t))
           (trans (sym (maybe-map-mul-left (kron z X P) (rc z s) P (X s) (λ u → kron-rc z X P s u) (gapp gs t)))
                  (cong (maybe′ (kron z X P) 0ℚ) (sym (gapp-pfKron z z′ gs s t)))))
  wit : act (selMaps (pfKron z z′ gs)) (kron z X P) ≈ᵗ kron z′ X Q
  wit y = trans (act-sel (pfKron z z′ gs) _ y)
          (trans (cong (λ q → maybe′ (kron z X P) 0ℚ (gapp (pfKron z z′ gs) q)) (sym (rc-unpair z′ y)))
          (trans (sym (at (proj₁ (unpair z′ y)) (proj₂ (unpair z′ y))))
                 (cong (kron z′ X Q) (rc-unpair z′ y))))

-- The same with the fixed factor on the right.
gkl : ∀ d e e′ → (Fin e′ → Maybe (Fin e)) → Fin (e′ ×ₙ d) → Maybe (Fin (e ×ₙ d))
gkl d e e′ g x = M.map (λ a → combine a (proj₂ (remQuot {e′} d x))) (g (proj₁ (remQuot {e′} d x)))

pfKronˡ : ∀ {ds es es′ fs fs′} → Zip _×ₙ_ es ds fs → Zip _×ₙ_ es′ ds fs′ → Pf es′ es → Pf fs′ fs
pfKronˡ end end [] = []
pfKronˡ (leg {e} {d} z) (leg {e′} z′) (g ∷ gs) = gkl d e e′ g ∷ pfKronˡ z z′ gs

gapp-pfKronˡ : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ es ds fs) (z′ : Zip _×ₙ_ es′ ds fs′) (gs : Pf es′ es)
  (t : Index es′) (s : Index ds) → gapp (pfKronˡ z z′ gs) (rc z′ t s) ≡ M.map (λ u → rc z u s) (gapp gs t)
gapp-pfKronˡ end end [] tt tt = refl
gapp-pfKronˡ (leg {e} {d} z) (leg {e′} {d} z′) (g ∷ gs) (a , ts) (b , ss) =
  trans (cong₂ consM
          (cong (λ r → M.map (λ a′ → combine a′ (proj₂ r)) (g (proj₁ r))) (FP.remQuot-combine {e′} {d} a b))
          (gapp-pfKronˡ z z′ gs ts ss))
        (consM-map (λ a′ → combine a′ b) (λ u → rc z u ss) (g a) (gapp gs ts))

SelRestricts-kron-left : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ es ds fs) (z′ : Zip _×ₙ_ es′ ds fs′)
  (X : Tensor ds) {P : Tensor es} {Q : Tensor es′} → SelRestricts P Q → SelRestricts (kron z P X) (kron z′ Q X)
SelRestricts-kron-left z z′ X {P} {Q} r =
  restricts (selMaps (pfKronˡ z z′ gs)) wit , SelMaps-selMaps (pfKronˡ z z′ gs)
  where
  gs = selPf (proj₂ r)
  at : ∀ (t : Index _) (s : Index _) →
    kron z′ Q X (rc z′ t s) ≡ maybe′ (kron z P X) 0ℚ (gapp (pfKronˡ z z′ gs) (rc z′ t s))
  at t s = trans (kron-rc z′ Q X t s)
           (trans (cong (ℚ._* X s) (sel-entry r t))
           (trans (sym (maybe-map-mul (kron z P X) (λ u → rc z u s) P (X s) (λ u → kron-rc z P X u s) (gapp gs t)))
                  (cong (maybe′ (kron z P X) 0ℚ) (sym (gapp-pfKronˡ z z′ gs t s)))))
  wit : act (selMaps (pfKronˡ z z′ gs)) (kron z P X) ≈ᵗ kron z′ Q X
  wit y = trans (act-sel (pfKronˡ z z′ gs) _ y)
          (trans (cong (λ q → maybe′ (kron z P X) 0ℚ (gapp (pfKronˡ z z′ gs) q)) (sym (rc-unpair z′ y)))
          (trans (sym (at (proj₁ (unpair z′ y)) (proj₂ (unpair z′ y))))
                 (cong (kron z′ Q X) (rc-unpair z′ y))))
