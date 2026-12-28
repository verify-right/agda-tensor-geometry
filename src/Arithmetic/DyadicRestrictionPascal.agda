{-# OPTIONS --safe --without-K #-}
-- Pascal regrouping of the word tree Tₙ of (X ⊕ X′)ⁿ.
-- Part 1: copies on the left,  copies m (X ⊗ Y)  ⪰  copies m X ⊗ Y  (mirror of `SelRestricts-copies-kron-right`).
module Arithmetic.DyadicRestrictionPascal where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_*_ to _×ₙ_; _+_ to _+ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_)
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
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg; shG; shH; zG; zH)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage; baseDist)
open import Arithmetic.DyadicRestrictionCopiesKron using (Qv; nf; dgv; eqQ; copies-nf; ite)
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionKronComm using (qy; ty; nf-eta)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; pairIx; pairIx-unpair; module Ops)
open Ops CS using (kron; direct; power; kron-pairIx)

------------------------------------------------------------------------
-- Part 1.  Index map on one leg: (a , s) , t  ↦  a , (s , t).

-- block numbers are those of the first factor
qzl : ∀ {m ds es fs} → Zip _×ₙ_ ds es fs → Qv m ds → Qv m fs
qzl end tt = tt
qzl (leg z) (a , as) = a , qzl z as

eqQ-qzl : ∀ {m ds es fs} (z : Zip _×ₙ_ ds es fs) (c : Fin m) (as : Qv m ds) → eqQ c fs (qzl z as) ≡ eqQ c ds as
eqQ-qzl end c tt = refl
eqQ-qzl (leg z) c (a , as) = cong (λ r → ite (c FP.≟ a) r 0ℚ) (eqQ-qzl z c as)

dgv-qzl : ∀ {m ds es fs} (z : Zip _×ₙ_ ds es fs) (as : Qv m ds) → dgv m fs (qzl z as) ≡ dgv m ds as
dgv-qzl end tt = refl
dgv-qzl (leg z) (a , as) = eqQ-qzl z a as

gcl : ∀ m d e → Fin ((m ×ₙ d) ×ₙ e) → Maybe (Fin (m ×ₙ (d ×ₙ e)))
gcl m d e i =
  just (combine (proj₁ (remQuot {m} d (proj₁ (remQuot {m ×ₙ d} e i))))
                (combine (proj₂ (remQuot {m} d (proj₁ (remQuot {m ×ₙ d} e i)))) (proj₂ (remQuot {m ×ₙ d} e i))))

gcl-combine : ∀ m d e (a : Fin m) (s : Fin d) (t : Fin e) → gcl m d e (combine (combine a s) t) ≡ just (combine a (combine s t))
gcl-combine m d e a s t =
  trans (cong (λ r → just (combine (proj₁ (remQuot {m} d (proj₁ r))) (combine (proj₂ (remQuot {m} d (proj₁ r))) (proj₂ r))))
              (FP.remQuot-combine {m ×ₙ d} {e} (combine a s) t))
        (cong (λ r → just (combine (proj₁ r) (combine (proj₂ r) t))) (FP.remQuot-combine {m} {d} a s))

pfCl : ∀ m {ds es fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ (map (m ×ₙ_) ds) es fs′ → Pf fs′ (map (m ×ₙ_) fs)
pfCl m end end = []
pfCl m (leg {d} {e} z) (leg z′) = gcl m d e ∷ pfCl m z z′

gapp-pfCl : ∀ m {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ (map (m ×ₙ_) ds) es fs′)
  (a : Qv m ds) (s : Index ds) (t : Index es) →
  gapp (pfCl m z z′) (pairIx z′ (nf m ds a s) t) ≡ just (nf m fs (qzl z a) (pairIx z s t))
gapp-pfCl m end end tt tt tt = refl
gapp-pfCl m (leg {d} {e} z) (leg z′) (a , as) (s , ss) (t , ts) =
  trans (cong₂ consM (gcl-combine m d e a s t) (gapp-pfCl m z z′ as ss ts)) refl

private
  assoc-mid : ∀ x y z → (x ℚ.* y) ℚ.* z ≡ x ℚ.* (y ℚ.* z)
  assoc-mid = QP.*-assoc

SelRestricts-copies-kron-left : ∀ m {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ (map (m ×ₙ_) ds) es fs′)
  (X : Tensor ds) (Y : Tensor es) → SelRestricts (copies m (kron z X Y)) (kron z′ (copies m X) Y)
SelRestricts-copies-kron-left m {ds} {es} {fs} z z′ X Y =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfCl m z z′
  at : ∀ (a : Qv m ds) (s : Index ds) (t : Index es) →
    act (selMaps pf) (copies m (kron z X Y)) (pairIx z′ (nf m ds a s) t) ≡ kron z′ (copies m X) Y (pairIx z′ (nf m ds a s) t)
  at a s t =
    trans (act-sel pf _ _)
    (trans (cong (maybe′ (copies m (kron z X Y)) 0ℚ) (gapp-pfCl m z z′ a s t))
    (trans (copies-nf m fs (kron z X Y) (qzl z a) (pairIx z s t))
    (trans (cong₂ ℚ._*_ (dgv-qzl z a) (kron-pairIx z X Y s t))
    (trans (sym (assoc-mid (dgv m ds a) (X s) (Y t)))
    (trans (cong (ℚ._* Y t) (sym (copies-nf m ds X a s)))
           (sym (kron-pairIx z′ (copies m X) Y (nf m ds a s) t)))))))
  wit : act (selMaps pf) (copies m (kron z X Y)) ≈ᵗ kron z′ (copies m X) Y
  wit x =
    trans (cong (act (selMaps pf) _) (sym (pairIx-unpair z′ x)))
    (trans (cong (λ q → act (selMaps pf) (copies m (kron z X Y)) (pairIx z′ q (proj₂ (unpair z′ x)))) (nf-eta m ds (proj₁ (unpair z′ x))))
    (trans (at (qy m ds (proj₁ (unpair z′ x))) (ty m ds (proj₁ (unpair z′ x))) (proj₂ (unpair z′ x)))
    (trans (cong (λ q → kron z′ (copies m X) Y (pairIx z′ q (proj₂ (unpair z′ x)))) (sym (nf-eta m ds (proj₁ (unpair z′ x)))))
           (cong (kron z′ (copies m X) Y) (pairIx-unpair z′ x)))))

------------------------------------------------------------------------
-- Part 2.  The Pascal rows.
-- A `Stage ds es` is a tensor with its leg sizes `qs` and a `Dist` that records their rank.  The three operations
--     X ⊗ –,   X′ ⊗ –,   – ⊕ –
-- on stages compute their shapes (`shG`, `shH`, `sS`) and zips, so no shape equation is ever stated.
-- Row n lists the tensors Gₙ,ⱼ (j = 0 … n) with
--     Gₙ₊₁,ⱼ = X ⊗ Gₙ,ⱼ₋₁ ⊕ X′ ⊗ Gₙ,ⱼ     (Pascal's rule, in the word tree: j counts the letters X).

gD : ∀ {ds es ps} (D : Dist ds es ps) → Dist ds es (shG D)
gD end = end
gD (leg D) = leg (gD D)
hD : ∀ {ds es ps} (D : Dist ds es ps) → Dist ds es (shH D)
hD end = end
hD (leg D) = leg (hD D)

-- leg sizes of a direct sum of two stages
sS : ∀ {ds es ps ps′} → Dist ds es ps → Dist ds es ps′ → Shape
sS end end = []
sS (leg {p = p} D) (leg {p = p′} D′) = (p +ₙ p′) ∷ sS D D′

zSum : ∀ {ds es ps ps′} (D : Dist ds es ps) (D′ : Dist ds es ps′) → Zip _+ₙ_ ps ps′ (sS D D′)
zSum end end = end
zSum (leg D) (leg D′) = leg (zSum D D′)

sD : ∀ {ds es ps ps′} (D : Dist ds es ps) (D′ : Dist ds es ps′) → Dist ds es (sS D D′)
sD end end = end
sD (leg D) (leg D′) = leg (sD D D′)

kronL kronR : ∀ {ds es} → Tensor ds → Tensor es → Stage ds es → Stage ds es
kronL X X′ (stage ps D T) = stage (shG D) (gD D) (kron (zG D) X T)
kronR X X′ (stage ps D T) = stage (shH D) (hD D) (kron (zH D) X′ T)

infixl 6 _⊕ₛ_
_⊕ₛ_ : ∀ {ds es} → Stage ds es → Stage ds es → Stage ds es
stage ps D T ⊕ₛ stage ps′ D′ T′ = stage (sS D D′) (sD D D′) (direct (zSum D D′) T T′)

-- s ⊕ t₁ ⊕ … ⊕ tₖ (right-nested)
sumC : ∀ {ds es n} → Stage ds es → Vec (Stage ds es) n → Stage ds es
sumC s []       = s
sumC s (t ∷ ts) = s ⊕ₛ sumC t ts

sumV : ∀ {ds es n} → Vec (Stage ds es) (suc n) → Stage ds es
sumV (s ∷ ss) = sumC s ss

-- Pascal step: [t₀ … tₙ] ↦ [X′t₀, Xt₀ ⊕ X′t₁, …, Xtₙ₋₁ ⊕ X′tₙ, Xtₙ]
ins : ∀ {ds es n} → Tensor ds → Tensor es → Stage ds es → Vec (Stage ds es) (suc n) → Vec (Stage ds es) (suc (suc n))
ins X X′ t (h ∷ rest) = kronR X X′ t ∷ (kronL X X′ t ⊕ₛ h) ∷ rest

pascal : ∀ {ds es n} → Tensor ds → Tensor es → Vec (Stage ds es) (suc n) → Vec (Stage ds es) (suc (suc n))
pascal X X′ (t ∷ [])        = kronR X X′ t ∷ kronL X X′ t ∷ []
pascal X X′ (t ∷ r@(_ ∷ _)) = ins X X′ t (pascal X X′ r)

row : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Tensor ds → Tensor es → ∀ n → Vec (Stage ds es) (suc n)
row {fs = fs} z X X′ zero    = stage (map (_^ 0) fs) (baseDist z) (power (direct z X X′) 0) ∷ []
row z X X′ (suc n) = pascal X X′ (row z X X′ n)

-- Gₙ = ⊕ⱼ Gₙ,ⱼ
G : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Tensor ds → Tensor es → ∀ n → Stage ds es
G z X X′ n = sumV (row z X X′ n)
