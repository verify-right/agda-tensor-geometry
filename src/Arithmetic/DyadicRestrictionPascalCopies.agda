{-# OPTIONS --safe --without-K #-}
-- Pascal rows as copies, part 1: kron with copies on the right, in the direction
--     X ⊗ copies m Y  ⪰  copies m (X ⊗ Y)
-- (the converse of `SelRestricts-copies-kron-right`), and selector restrictions under `copies`.
module Arithmetic.DyadicRestrictionPascalCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_*_ to _×ₙ_; _+_ to _+ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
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
open import Arithmetic.DyadicRestrictionPowerDirect using (kron-rc; rc-unpair)
open import Arithmetic.DyadicRestrictionCopiesKron using (rc; Qv; nf; dgv; eqQ; copies-nf)
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionKronComm using (qy; ty; nf-eta; qz; dgv-qz; SelRestricts-kron-comm; SelRestricts-kron-assocL; SelRestricts-kron-assocR)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg; zG; zH)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage; SelRestricts-kron-left)
open import Arithmetic.DyadicRestrictionCopies using (copiesMaps; copies-act; copies-cong)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (SelMaps-copies0)
open import Arithmetic.DyadicRestrictionDirectLemmas using (copies-add-rev)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (copies-add)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; power-step; module Ops)
open Ops CS using (kron; direct; power)

------------------------------------------------------------------------
-- Index map on one leg:  combine a (combine s t) ↦ combine s (combine a t).

grc : ∀ m d e → Fin (m ×ₙ (d ×ₙ e)) → Maybe (Fin (d ×ₙ (m ×ₙ e)))
grc m d e i =
  just (combine (proj₁ (remQuot {d} e (proj₂ (remQuot {m} (d ×ₙ e) i))))
                (combine (proj₁ (remQuot {m} (d ×ₙ e) i)) (proj₂ (remQuot {d} e (proj₂ (remQuot {m} (d ×ₙ e) i))))))

grc-combine : ∀ m d e (a : Fin m) (s : Fin d) (t : Fin e) → grc m d e (combine a (combine s t)) ≡ just (combine s (combine a t))
grc-combine m d e a s t =
  trans (cong (λ r → just (combine (proj₁ (remQuot {d} e (proj₂ r))) (combine (proj₁ r) (proj₂ (remQuot {d} e (proj₂ r))))))
              (FP.remQuot-combine {m} {d ×ₙ e} a (combine s t)))
        (cong (λ r → just (combine (proj₁ r) (combine a (proj₂ r)))) (FP.remQuot-combine {d} {e} s t))

-- block numbers are those of the second factor
qzr : ∀ {m ds es fs} → Zip _×ₙ_ ds es fs → Qv m fs → Qv m es
qzr end tt = tt
qzr (leg z) (a , as) = a , qzr z as

dgv-qzr : ∀ {m ds es fs} (z : Zip _×ₙ_ ds es fs) (as : Qv m fs) → dgv m es (qzr z as) ≡ dgv m fs as
dgv-qzr z as = sym (trans (cong (dgv _ _) (sym (qz-qzr z as))) (dgv-qz z (qzr z as)))
  where
  qz-qzr : ∀ {m ds es fs} (z : Zip _×ₙ_ ds es fs) (as : Qv m fs) → qz z (qzr z as) ≡ as
  qz-qzr end tt = refl
  qz-qzr (leg z) (a , as) = cong (a ,_) (qz-qzr z as)

pfCr′ : ∀ m {ds es fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ ds (map (m ×ₙ_) es) fs′ → Pf (map (m ×ₙ_) fs) fs′
pfCr′ m end end = []
pfCr′ m (leg {d} {e} z) (leg z′) = grc m d e ∷ pfCr′ m z z′

gapp-pfCr′ : ∀ m {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds (map (m ×ₙ_) es) fs′)
  (a : Qv m fs) (s : Index ds) (t : Index es) →
  gapp (pfCr′ m z z′) (nf m fs a (rc z s t)) ≡ just (rc z′ s (nf m es (qzr z a) t))
gapp-pfCr′ m end end tt tt tt = refl
gapp-pfCr′ m (leg {d} {e} z) (leg z′) (a , as) (s , ss) (t , ts) =
  trans (cong₂ consM (grc-combine m d e a s t) (gapp-pfCr′ m z z′ as ss ts)) refl

private
  comm-assoc : ∀ x y z → x ℚ.* (y ℚ.* z) ≡ y ℚ.* (x ℚ.* z)
  comm-assoc x y z = trans (sym (QP.*-assoc x y z)) (trans (cong (ℚ._* z) (QP.*-comm x y)) (QP.*-assoc y x z))

SelRestricts-kron-copies-right : ∀ m {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds (map (m ×ₙ_) es) fs′)
  (X : Tensor ds) (Y : Tensor es) → SelRestricts (kron z′ X (copies m Y)) (copies m (kron z X Y))
SelRestricts-kron-copies-right m {ds} {es} {fs} z z′ X Y =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfCr′ m z z′
  at : ∀ (a : Qv m fs) (s : Index ds) (t : Index es) →
    act (selMaps pf) (kron z′ X (copies m Y)) (nf m fs a (rc z s t)) ≡ copies m (kron z X Y) (nf m fs a (rc z s t))
  at a s t =
    trans (act-sel pf _ _)
    (trans (cong (maybe′ (kron z′ X (copies m Y)) 0ℚ) (gapp-pfCr′ m z z′ a s t))
    (trans (kron-rc z′ X (copies m Y) s (nf m es (qzr z a) t))
    (trans (cong (X s ℚ.*_) (copies-nf m es Y (qzr z a) t))
    (trans (comm-assoc (X s) (dgv m es (qzr z a)) (Y t))
    (trans (cong₂ ℚ._*_ (dgv-qzr z a) (sym (kron-rc z X Y s t)))
           (sym (copies-nf m fs (kron z X Y) a (rc z s t))))))))
  wit : act (selMaps pf) (kron z′ X (copies m Y)) ≈ᵗ copies m (kron z X Y)
  wit y =
    trans (cong (act (selMaps pf) _) (nf-eta m fs y))
    (trans (cong (λ u → act (selMaps pf) (kron z′ X (copies m Y)) (nf m fs (qy m fs y) u)) (sym (rc-unpair z (ty m fs y))))
    (trans (at (qy m fs y) (proj₁ (unpair z (ty m fs y))) (proj₂ (unpair z (ty m fs y))))
    (trans (cong (copies m (kron z X Y)) (cong (nf m fs (qy m fs y)) (rc-unpair z (ty m fs y))))
           (cong (copies m (kron z X Y)) (sym (nf-eta m fs y))))))

------------------------------------------------------------------------
-- Selector restrictions under `copies`.

SelMaps-copies : ∀ {es ds} m {As : Maps es ds} → SelMaps As → SelMaps (copiesMaps m As)
SelMaps-copies zero    {As} s = SelMaps-copies0 As
SelMaps-copies (suc m) s      = SelMaps-dsum s (SelMaps-copies m s)

SelRestricts-copies : ∀ {ds es} m {Z : Tensor ds} {Y : Tensor es} → SelRestricts Z Y → SelRestricts (copies m Z) (copies m Y)
SelRestricts-copies m {Z} (restricts As w , s) =
  restricts (copiesMaps m As) (λ x → trans (copies-act m As Z x) (copies-cong m w x)) , SelMaps-copies m s

copies-≡ : ∀ {ds} {a b : ℕ} → a ≡ b → (Z : Tensor ds) → SelRestricts (copies a Z) (copies b Z)
copies-≡ refl Z = SelRestricts-refl _
