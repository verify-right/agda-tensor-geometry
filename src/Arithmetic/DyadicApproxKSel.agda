{-# OPTIONS --safe --without-K #-}
-- Transport of `ApproxK` along selector restrictions.
--
--     S ⪰ S′,  T′ ⪰ T  (selector restrictions),  ApproxK h s e n S′ T′
--         ⇒  ApproxK (h + ((n+a) + a)) s e n S T          (leg sizes of S′ ≤ 2^a)
--
-- The copies of S restrict to the copies of S′ (`SelRestricts-copies`), then to Pₙ′ (height h, cost n+a for the
-- middle dimensions), then to the entries of Pₙ′ selected by T′ ⪰ T (cost a).  The new Pₙ, Gₙ, Lₙ are the images of
-- Pₙ′, Gₙ′, Lₙ′ under the selector family of T′ ⪰ T: every entry is an entry of the old tensor or 0,
-- so `Div2` and `Small` are preserved and the splitting T = P + (G + L) holds entrywise.
module Arithmetic.DyadicApproxKSel where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _^_) renaming (_+_ to _+ₙ_)
import Data.Nat.Properties as NP
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_; con)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; HtRestricts-mono; Div2; Small)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Arithmetic.DyadicRestrictionOtimes2 using (selMaps; SelMaps-selMaps; gapp; act-sel)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts→Ht; SelMaps→HtMaps)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionPascalCopies using (SelRestricts-copies)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (selPf; sel-entry)
open import Arithmetic.DyadicApproxKDirect using (count-le)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)

maybe-pres : ∀ {A : Set} (Q : ℚ → Set) → Q 0ℚ → (F : A → ℚ) → (∀ u → Q (F u)) → ∀ m → Q (maybe′ F 0ℚ m)
maybe-pres Q q0 F hF nothing  = q0
maybe-pres Q q0 F hF (just u) = hF u

split-maybe : ∀ {A : Set} (m : Maybe A) (T P G L : A → ℚ) → (∀ u → T u ≡ P u ℚ.+ (G u ℚ.+ L u)) →
  maybe′ T 0ℚ m ≡ maybe′ P 0ℚ m ℚ.+ (maybe′ G 0ℚ m ℚ.+ maybe′ L 0ℚ m)
split-maybe nothing  T P G L h = sym (trans (cong (ℚ._+_ 0ℚ) (QP.+-identityˡ 0ℚ)) (QP.+-identityˡ 0ℚ))
split-maybe (just u) T P G L h = h u

ApproxK-sel : ∀ {gs gs′ h s en n a} {S T : Tensor gs} {S′ T′ : Tensor gs′} → Dims a gs′ →
  SelRestricts S S′ → (r : SelRestricts T′ T) → ApproxK h s en n S′ T′ → ApproxK (h +ₙ ((n +ₙ a) +ₙ a)) s en n S T
ApproxK-sel {gs} {gs′} {h = h} {s} {en} {n} {a} {S} {T} {S′} {T′} da r1 r2 A = record
  { m = m
  ; m-bound = ApproxK.m-bound A
  ; Pₙ = pick (ApproxK.Pₙ A)
  ; Gₙ = pick (ApproxK.Gₙ A)
  ; Lₙ = pick (ApproxK.Lₙ A)
  ; restr = HtRestricts-mono le
      (HtRestricts-trans da
        (HtRestricts-trans (Dims-copies {n} {a} (count-le s m n (ApproxK.m-bound A)) da)
          (SelRestricts→Ht (SelRestricts-copies m r1)) (ApproxK.restr A))
        selHt)
  ; high = λ y → subst (Div2 en) (sym (act-sel pf (ApproxK.Gₙ A) y))
                   (maybe-pres (Div2 en) (Div2-zero en) (ApproxK.Gₙ A) (ApproxK.high A) (gapp pf y))
  ; low = λ y → subst (Small en) (sym (act-sel pf (ApproxK.Lₙ A) y))
                   (maybe-pres (Small en) (Small-zero en) (ApproxK.Lₙ A) (ApproxK.low A) (gapp pf y))
  ; split = λ y →
      trans (sel-entry r2 y)
        (trans (split-maybe (gapp pf y) T′ (ApproxK.Pₙ A) (ApproxK.Gₙ A) (ApproxK.Lₙ A) (ApproxK.split A))
          (sym (cong₂ ℚ._+_ (act-sel pf (ApproxK.Pₙ A) y)
                  (cong₂ ℚ._+_ (act-sel pf (ApproxK.Gₙ A) y) (act-sel pf (ApproxK.Lₙ A) y)))))
  }
  where
  m = ApproxK.m A
  pf = selPf (proj₂ r2)
  pick : Tensor gs′ → Tensor gs
  pick P = act (selMaps pf) P
  selHt : HtRestricts 0 (ApproxK.Pₙ A) (pick (ApproxK.Pₙ A))
  selHt = restricts (selMaps pf) (λ _ → refl) , SelMaps→HtMaps (SelMaps-selMaps pf)
  le : (0 +ₙ ((h +ₙ 0) +ₙ (n +ₙ a))) +ₙ a ≤ h +ₙ ((n +ₙ a) +ₙ a)
  le = NP.≤-reflexive (solve 3 (λ h n a → (con 0 :+ ((h :+ con 0) :+ (n :+ a))) :+ a := h :+ ((n :+ a) :+ a)) refl h n a)
