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
open import Arithmetic.DyadicRestrictionPowerDirect using (consM-map; kron-rc; rc-unpair)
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
