{-# OPTIONS --safe --without-K #-}
-- Bookkeeping for the blocks C(n,j)·(Yʲ ⊗ Zⁿ⁻ʲ) of a power of a direct sum.
--
--   choose-le     C(n,j) ≤ 2ⁿ
--   Dims-trow     the leg sizes of every block are ≤ 2^(n + σ·n + σ′·n)   (linear in n)
--   trow-lift     a per-block ApproxK at all (j,k) with j + k = n gives ApproxK for all rows `trowTn z _ _ n n 0 i`
--   zprod, ApproxK-kron-zip
--                 the product zip of `block` and the zip `pz` of `Pjk` have the same shape and are equal
--                 after transport, so `block` statements apply to `Pjk` (the zip is a proof-irrelevant index).
module Arithmetic.DyadicApproxKPerBlockShapes where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionOtimes4 using (Dims-zip; scaleShape; scaleZ)
open import Arithmetic.DyadicRestrictionTransitive using (Dims-power; Dims-mono)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist)
open import Arithmetic.DyadicRestrictionPascal using (_⊕ₛ_; sumV)
open import Arithmetic.DyadicRestrictionPascalCopies using (choose; pq; pz; pdist; dpx; dpy; dscale; Pjk)
open import Arithmetic.DyadicApproxKFoldHetero using (Sh)
open import Arithmetic.DyadicApproxKPowerBlocks using (tgtSh; trowSh; trowTn)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (kron; power)

private
  variable
    ds es fs : List ℕ

------------------------------------------------------------------------
-- C(n,j) ≤ 2ⁿ

choose-le : ∀ n j → choose n j ≤ 2 ^ n
choose-le zero    zero    = s≤s z≤n
choose-le zero    (suc j) = z≤n
choose-le (suc n) zero    = NP.m^n>0 2 (suc n)
choose-le (suc n) (suc j) =
  NP.≤-trans (NP.+-mono-≤ (choose-le n j) (choose-le n (suc j))) (NP.≤-reflexive (cong (2 ^ n +ₙ_) (sym (NP.+-identityʳ (2 ^ n)))))

------------------------------------------------------------------------
-- Leg sizes

Dims-tgt : ∀ {σ σ′ t c} (z : Zip _+ₙ_ ds es fs) j k → Dims σ ds → Dims σ′ es → c ≤ 2 ^ t →
  Dims (t +ₙ (σ ×ₙ j +ₙ σ′ ×ₙ k)) (Sh.qs (tgtSh z c j k))
Dims-tgt {σ = σ} {σ′ = σ′} {t = t} {c = c} z j k dσ dσ′ ct =
  Dims-copies {t} {σ ×ₙ j +ₙ σ′ ×ₙ k} {c} ct
    (Dims-zip {a = σ ×ₙ j} {b = σ′ ×ₙ k} (pz (dpx z j) (dpy z k)) (Dims-power {σ} j dσ) (Dims-power {σ′} k dσ′))

-- every row of the table of blocks
Dims-trow : ∀ {σ σ′ n} (z : Zip _+ₙ_ ds es fs) → Dims σ ds → Dims σ′ es →
  ∀ m j (i : Fin (suc m)) → j +ₙ m ≤ n → Dims (n +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)) (Sh.qs (trowSh z n m j i))
Dims-trow {σ = σ} {σ′ = σ′} {n = n} z dσ dσ′ zero    j Fin.zero    le =
  Dims-mono (NP.+-monoʳ-≤ n (NP.+-mono-≤ (NP.*-monoʳ-≤ σ (NP.≤-trans (NP.m≤m+n j 0) le)) (NP.*-monoʳ-≤ σ′ z≤n)))
    (Dims-tgt {σ = σ} {σ′ = σ′} {t = n} z j 0 dσ dσ′ (choose-le n j))
Dims-trow {σ = σ} {σ′ = σ′} {n = n} z dσ dσ′ (suc m) j Fin.zero    le =
  Dims-mono (NP.+-monoʳ-≤ n (NP.+-mono-≤ (NP.*-monoʳ-≤ σ (NP.≤-trans (NP.m≤m+n j (suc m)) le)) (NP.*-monoʳ-≤ σ′ (NP.≤-trans (NP.m≤n+m (suc m) j) le))))
    (Dims-tgt {σ = σ} {σ′ = σ′} {t = n} z j (suc m) dσ dσ′ (choose-le n j))
Dims-trow {σ = σ} {σ′ = σ′} {n = n} z dσ dσ′ (suc m) j (Fin.suc i) le =
  Dims-trow {σ = σ} {σ′ = σ′} {n = n} z dσ dσ′ m (suc j) i (subst (_≤ n) (NP.+-suc j m) le)

------------------------------------------------------------------------
-- From the blocks (j,k), j + k = n, to the rows

trow-lift : ∀ {d e ds es fs H s E n} (z : Zip _+ₙ_ (d ∷ ds) (e ∷ es) fs) (Y X : Tensor (d ∷ ds)) (Z : Tensor (e ∷ es)) →
  (∀ j k → j +ₙ k ≡ n → ApproxK H s E n (copies (choose n j) (Pjk z Y Z j k)) (copies (choose n j) (Pjk z X Z j k))) →
  ∀ m j (i : Fin (suc m)) → j +ₙ m ≡ n → ApproxK H s E n (trowTn z Y Z n m j i) (trowTn z X Z n m j i)
trow-lift z Y X Z Bl zero    j Fin.zero    pf = Bl j 0 pf
trow-lift z Y X Z Bl (suc m) j Fin.zero    pf = Bl j (suc m) pf
trow-lift z Y X Z Bl (suc m) j (Fin.suc i) pf = trow-lift z Y X Z Bl m (suc j) i (trans (sym (NP.+-suc j m)) pf)

------------------------------------------------------------------------
-- The product zip of `block` agrees with the zip `pz` used by `Pjk`

pS : Zip _+ₙ_ ds es fs → Shape
pS end = []
pS (leg {d} {e} z) = (d ×ₙ e) ∷ pS z

zprod : (z : Zip _+ₙ_ ds es fs) → Zip _×ₙ_ ds es (pS z)
zprod end = end
zprod (leg z) = leg (zprod z)

shape-eq : ∀ j k (z : Zip _+ₙ_ ds es fs) → scaleShape (_^ j) (_^ k) (zprod z) ≡ pq (dpx z j) (dpy z k)
shape-eq j k end = refl
shape-eq j k (leg z) = cong (_ ∷_) (shape-eq j k z)

leg-cast : ∀ {x y P Q r r′} (eq : r ≡ r′) (u : Zip _×ₙ_ P Q r) (u′ : Zip _×ₙ_ P Q r′) →
  subst (Zip _×ₙ_ P Q) eq u ≡ u′ →
  subst (Zip _×ₙ_ (x ∷ P) (y ∷ Q)) (cong ((x ×ₙ y) ∷_) eq) (leg u) ≡ leg u′
leg-cast refl u .u refl = refl

zip-eq : ∀ j k (z : Zip _+ₙ_ ds es fs) →
  subst (Zip _×ₙ_ (map (_^ j) ds) (map (_^ k) es)) (shape-eq j k z) (scaleZ (_^ j) (_^ k) (zprod z)) ≡ pz (dpx z j) (dpy z k)
zip-eq j k end = refl
zip-eq j k (leg z) = leg-cast (shape-eq j k z) (scaleZ (_^ j) (_^ k) (zprod z)) (pz (dpx z j) (dpy z k)) (zip-eq j k z)

-- ApproxK of kron is independent of the zip, up to transport of the shape.
ApproxK-kron-zip : ∀ {P Q r r′ H s E n} {A A′ : Tensor P} {B B′ : Tensor Q} (eq : r ≡ r′) (u : Zip _×ₙ_ P Q r) (u′ : Zip _×ₙ_ P Q r′) →
  subst (Zip _×ₙ_ P Q) eq u ≡ u′ → ApproxK H s E n (kron u A B) (kron u A′ B′) → ApproxK H s E n (kron u′ A B) (kron u′ A′ B′)
ApproxK-kron-zip refl u .u refl a = a
