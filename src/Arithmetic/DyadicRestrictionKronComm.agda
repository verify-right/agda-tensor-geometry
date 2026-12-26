{-# OPTIONS --safe --without-K #-}
-- Commutativity of the Kronecker product as a selector restriction:
--     SelRestricts (kron z X Y) (kron z′ Y X)
-- The leg sizes d·e and e·d differ propositionally, so the index map is explicit:
-- on one leg it is the total map  x ↦ combine (snd (remQuot x)) (fst (remQuot x)).
module Arithmetic.DyadicRestrictionKronComm where

open import Data.Nat.Base as ℕ using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Base using (Fin; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionPowerDirect using (kron-rc; rc-unpair; consM-map)
open import Arithmetic.DyadicRestrictionCopiesKron using (rc)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (sel-entry)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; module Ops)
open Ops CS using (kron)

-- One leg: swap the two factors of the combined index.
gsw : ∀ d e → Fin (e ×ₙ d) → Maybe (Fin (d ×ₙ e))
gsw d e x = just (combine (proj₂ (remQuot {e} d x)) (proj₁ (remQuot {e} d x)))

pfSw : ∀ {ds es fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ es ds fs′ → Pf fs′ fs
pfSw end end = []
pfSw (leg {d} {e} z) (leg z′) = gsw d e ∷ pfSw z z′

gsw-combine : ∀ d e (b : Fin e) (a : Fin d) → gsw d e (combine b a) ≡ just (combine a b)
gsw-combine d e b a = cong (λ r → just (combine (proj₂ r) (proj₁ r))) (FP.remQuot-combine {e} {d} b a)

gapp-pfSw : ∀ {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ es ds fs′) (s : Index ds) (t : Index es) →
  gapp (pfSw z z′) (rc z′ t s) ≡ just (rc z s t)
gapp-pfSw end end tt tt = refl
gapp-pfSw (leg {d} {e} z) (leg z′) (a , ss) (b , ts) =
  trans (cong₂ consM (gsw-combine d e b a) (gapp-pfSw z z′ ss ts)) refl

SelRestricts-kron-comm : ∀ {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ es ds fs′)
  (X : Tensor ds) (Y : Tensor es) → SelRestricts (kron z X Y) (kron z′ Y X)
SelRestricts-kron-comm z z′ X Y =
  restricts (selMaps (pfSw z z′)) wit , SelMaps-selMaps (pfSw z z′)
  where
  at : ∀ (t : Index _) (s : Index _) →
    act (selMaps (pfSw z z′)) (kron z X Y) (rc z′ t s) ≡ kron z′ Y X (rc z′ t s)
  at t s = trans (act-sel (pfSw z z′) _ (rc z′ t s))
           (trans (cong (maybe′ (kron z X Y) 0ℚ) (gapp-pfSw z z′ s t))
           (trans (kron-rc z X Y s t)
           (trans (QP.*-comm (X s) (Y t))
                  (sym (kron-rc z′ Y X t s)))))
  wit : act (selMaps (pfSw z z′)) (kron z X Y) ≈ᵗ kron z′ Y X
  wit y = trans (cong (act (selMaps (pfSw z z′)) (kron z X Y)) (sym (rc-unpair z′ y)))
          (trans (at (proj₁ (unpair z′ y)) (proj₂ (unpair z′ y)))
                 (cong (kron z′ Y X) (rc-unpair z′ y)))
