{-# OPTIONS --safe --without-K #-}
-- Pascal rows as copies, part 1: kron with copies on the right, in the direction
--     X ⊗ copies m Y  ⪰  copies m (X ⊗ Y)
-- (the converse of `SelRestricts-copies-kron-right`), and selector restrictions under `copies`.
module Arithmetic.DyadicRestrictionPascalCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_*_ to _×ₙ_; _+_ to _+ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; head; tail)
import Data.Nat.Properties as NP
open import Data.Nat.Base using (_<_; s≤s)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionPowerDirect using ()
open import Arithmetic.DyadicRestrictionCopiesKron using (Qv; nf; dgv; eqQ; copies-nf)
open import Data.Unit.Base using (tt)
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionKronComm using (qy; ty; nf-eta; qz; dgv-qz; SelRestricts-kron-comm; SelRestricts-kron-assocL; SelRestricts-kron-assocR)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg; zG; zH)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage; SelRestricts-kron-left; baseDist)
open import Arithmetic.DyadicRestrictionCopies using (copiesMaps; copies-act; copies-cong)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (SelMaps-copies0)
open import Arithmetic.DyadicRestrictionDirectLemmas using (copies-add-rev)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (copies-add; zipAB)
open import Arithmetic.DyadicRestrictionKronComm using (SelRestricts-copies-kron-right)
open import Arithmetic.DyadicRestrictionPascal using (kronL; kronR; _⊕ₛ_; zSum; sD; sumV; sumC; pascal; ins; row; G)
open import Arithmetic.DyadicRestrictionPascal2 using (_≈ₛ_; _,,_; ⊕ₛ-cong; ≈ₛ-trans; ≈ₛ-refl; ≈ₛ-sym; kronL-cong; kronR-cong)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; pairIx; pairIx-unpair; power-step; module Ops)
open Ops CS using (kron; direct; power; kron-pairIx)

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
  gapp (pfCr′ m z z′) (nf m fs a (pairIx z s t)) ≡ just (pairIx z′ s (nf m es (qzr z a) t))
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
    act (selMaps pf) (kron z′ X (copies m Y)) (nf m fs a (pairIx z s t)) ≡ copies m (kron z X Y) (nf m fs a (pairIx z s t))
  at a s t =
    trans (act-sel pf _ _)
    (trans (cong (maybe′ (kron z′ X (copies m Y)) 0ℚ) (gapp-pfCr′ m z z′ a s t))
    (trans (kron-pairIx z′ X (copies m Y) s (nf m es (qzr z a) t))
    (trans (cong (X s ℚ.*_) (copies-nf m es Y (qzr z a) t))
    (trans (comm-assoc (X s) (dgv m es (qzr z a)) (Y t))
    (trans (cong₂ ℚ._*_ (dgv-qzr z a) (sym (kron-pairIx z X Y s t)))
           (sym (copies-nf m fs (kron z X Y) a (pairIx z s t))))))))
  wit : act (selMaps pf) (kron z′ X (copies m Y)) ≈ᵗ copies m (kron z X Y)
  wit y =
    trans (cong (act (selMaps pf) _) (nf-eta m fs y))
    (trans (cong (λ u → act (selMaps pf) (kron z′ X (copies m Y)) (nf m fs (qy m fs y) u)) (sym (pairIx-unpair z (ty m fs y))))
    (trans (at (qy m fs y) (proj₁ (unpair z (ty m fs y))) (proj₂ (unpair z (ty m fs y))))
    (trans (cong (copies m (kron z X Y)) (cong (nf m fs (qy m fs y)) (pairIx-unpair z (ty m fs y))))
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

------------------------------------------------------------------------
-- Leg sizes of powers, products and copies, all of the rank of a zip.
-- `Dist ds es p` witnesses that ds, es, p have equal rank; `pz` is the product zip of two such shapes.

pq : ∀ {ds es p q} → Dist ds es p → Dist ds es q → Shape
pq end end = []
pq (leg {p = p} D) (leg {p = q} E) = (p ×ₙ q) ∷ pq D E

pdist : ∀ {ds es p q} (D : Dist ds es p) (E : Dist ds es q) → Dist ds es (pq D E)
pdist end end = end
pdist (leg D) (leg E) = leg (pdist D E)

-- Dist p p q from Dist ds es p, Dist ds es q
dpp : ∀ {ds es p q} → Dist ds es p → Dist ds es q → Dist p p q
dpp end end = end
dpp (leg D) (leg E) = leg (dpp D E)

pz : ∀ {ds es p q} (D : Dist ds es p) (E : Dist ds es q) → Zip _×ₙ_ p q (pq D E)
pz D E = go (dpp D E) D E
  where
  go : ∀ {ds es p q} → Dist p p q → (D : Dist ds es p) (E : Dist ds es q) → Zip _×ₙ_ p q (pq D E)
  go end end end = end
  go (leg R) (leg D) (leg E) = leg (go R D E)

dX : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Dist ds es ds
dX end = end
dX (leg z) = leg (dX z)

dX′ : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Dist ds es es
dX′ end = end
dX′ (leg z) = leg (dX′ z)

-- powers of the legs of X, resp. X′
dpx : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → ∀ j → Dist ds es (map (_^ j) ds)
dpx end j = end
dpx (leg z) j = leg (dpx z j)

dpy : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → ∀ k → Dist ds es (map (_^ k) es)
dpy end k = end
dpy (leg z) k = leg (dpy z k)

dscale : ∀ {ds es p} (c : ℕ) → Dist ds es p → Dist ds es (map (c ×ₙ_) p)
dscale c end = end
dscale c (leg D) = leg (dscale c D)

-- X^j ⊗ X′^k
Pjk : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (j k : ℕ) → Tensor (pq (dpx z j) (dpy z k))
Pjk z X X′ j k = kron (pz (dpx z j) (dpy z k)) (power X j) (power X′ k)

-- the word-tree stage  c · (X^j ⊗ X′^k)
tgt : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (c j k : ℕ) → Stage ds es
tgt z X X′ c j k = stage _ (dscale c (pdist (dpx z j) (dpy z k))) (copies c (Pjk z X X′ j k))

------------------------------------------------------------------------
-- A.  X ⊗ (c · X^j ⊗ X′^k)  ≈  c · X^{j+1} ⊗ X′^k.

kronL-tgt : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (c j k : ℕ) →
  kronL X X′ (tgt z X X′ c j k) ≈ₛ tgt z X X′ c (suc j) k
kronL-tgt {ds} z X X′ c j k =
  SelRestricts-trans (SelRestricts-kron-copies-right c zL (zG (dscale c (pdist (dpx z j) (dpy z k)))) X (Pjk z X X′ j k))
    (SelRestricts-copies c (SelRestricts-kron-assocL (power-step ds j) (pz (dpx z (suc j)) (dpy z k)) (pz (dpx z j) (dpy z k)) zL X (power X j) (power X′ k))) ,,
  SelRestricts-trans (SelRestricts-copies c (SelRestricts-kron-assocR (power-step ds j) (pz (dpx z (suc j)) (dpy z k)) (pz (dpx z j) (dpy z k)) zL X (power X j) (power X′ k)))
    (SelRestricts-copies-kron-right c zL (zG (dscale c (pdist (dpx z j) (dpy z k)))) X (Pjk z X X′ j k))
  where zL = pz (dX z) (pdist (dpx z j) (dpy z k))

------------------------------------------------------------------------
-- B.  X′ ⊗ (c · X^j ⊗ X′^k)  ≈  c · X^j ⊗ X′^{k+1}.

kronR-tgt : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (c j k : ℕ) →
  kronR X X′ (tgt z X X′ c j k) ≈ₛ tgt z X X′ c j (suc k)
kronR-tgt {ds} {es} z X X′ c j k =
  SelRestricts-trans (SelRestricts-kron-copies-right c zE zH′ X′ Pt) (SelRestricts-copies c fwd) ,,
  SelRestricts-trans (SelRestricts-copies c bwd) (SelRestricts-copies-kron-right c zE zH′ X′ Pt)
  where
  Pt = Pjk z X X′ j k
  zH′ = zH (dscale c (pdist (dpx z j) (dpy z k)))
  zE   = pz (dX′ z) (pdist (dpx z j) (dpy z k))
  zPjk = pz (dpx z j) (dpy z k)
  zBA  = pz (dX′ z) (dpx z j)
  zBAk = pz (pdist (dX′ z) (dpx z j)) (dpy z k)
  zAB  = pz (dpx z j) (dX′ z)
  zABk = pz (pdist (dpx z j) (dX′ z)) (dpy z k)
  zF   = pz (dpx z j) (dpy z (suc k))
  A = power X j
  B = power X′ k
  fwd = SelRestricts-trans (SelRestricts-kron-assocL zBA zBAk zPjk zE X′ A B)
        (SelRestricts-trans (SelRestricts-kron-left zBAk zABk B (SelRestricts-kron-comm zBA zAB X′ A))
                            (SelRestricts-kron-assocR zAB zABk (power-step es k) zF A X′ B))
  bwd = SelRestricts-trans (SelRestricts-kron-assocL zAB zABk (power-step es k) zF A X′ B)
        (SelRestricts-trans (SelRestricts-kron-left zABk zBAk B (SelRestricts-kron-comm zAB zBA A X′))
                            (SelRestricts-kron-assocR zBA zBAk zPjk zE X′ A B))

------------------------------------------------------------------------
-- Binomial coefficients by Pascal's rule, so that the Pascal step is definitional.

choose : ℕ → ℕ → ℕ
choose n        zero    = 1
choose zero     (suc k) = 0
choose (suc n)  (suc k) = choose n k +ₙ choose n (suc k)

tgt-add : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (a b j k : ℕ) →
  tgt z X X′ a j k ⊕ₛ tgt z X X′ b j k ≈ₛ tgt z X X′ (a +ₙ b) j k
tgt-add {ds} z X X′ a b j k =
  SelRestricts-trans (SelRestricts-direct (zSum Da Db) (zipAB (a ×ₙ_) (b ×ₙ_) _) (SelRestricts-refl _) (SelRestricts-refl _))
                     (copies-add-rev a b (Pjk z X X′ j k)) ,,
  SelRestricts-trans (copies-add a b (Pjk z X X′ j k))
    (SelRestricts-direct (zipAB (a ×ₙ_) (b ×ₙ_) _) (zSum Da Db) (SelRestricts-refl _) (SelRestricts-refl _))
  where
  Da = dscale a (pdist (dpx z j) (dpy z k))
  Db = dscale b (pdist (dpx z j) (dpy z k))

-- M.  X ⊗ (a · X^j ⊗ X′^{k+1})  ⊕  X′ ⊗ (b · X^{j+1} ⊗ X′^k)  ≈  (a+b) · X^{j+1} ⊗ X′^{k+1}.
kron-merge : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (a b j k : ℕ) →
  kronL X X′ (tgt z X X′ a j (suc k)) ⊕ₛ kronR X X′ (tgt z X X′ b (suc j) k) ≈ₛ tgt z X X′ (a +ₙ b) (suc j) (suc k)
kron-merge z X X′ a b j k =
  ≈ₛ-trans (⊕ₛ-cong (kronL-tgt z X X′ a j (suc k)) (kronR-tgt z X X′ b (suc j) k)) (tgt-add z X X′ a b (suc j) (suc k))

------------------------------------------------------------------------
-- Binomial coefficients: the superdiagonal vanishes.

choose-large : ∀ n k → n < k → choose n k ≡ 0
choose-large zero    (suc k) _       = refl
choose-large (suc n) (suc k) (s≤s p) = cong₂ _+ₙ_ (choose-large n k p) (choose-large n (suc k) (NP.≤-step p))

choose-diag : ∀ n → choose (suc n) (suc n) ≡ choose n n
choose-diag n = trans (cong (choose n n +ₙ_) (choose-large n (suc n) NP.≤-refl)) (NP.+-identityʳ _)

tgt-coef : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) {c c′ : ℕ} → c ≡ c′ → ∀ j k →
  tgt z X X′ c j k ≈ₛ tgt z X X′ c′ j k
tgt-coef z X X′ refl j k = ≈ₛ-refl _

------------------------------------------------------------------------
-- Row n of the Pascal triangle of stages.
-- `Good r n j` for r = [tⱼ, tⱼ₊₁, …] (m + 1 entries): the entry for the i-th X is  C(n, j+i) copies of X^{j+i} ⊗ X′^{m-i};
-- the last entry has j + m = n.


------------------------------------------------------------------------
-- Row 0: the constant tensor 1 on all-ones legs is one copy of X⁰ ⊗ X′⁰.

eqQ-one : ∀ ds (a : Fin 1) (as : Qv 1 ds) → eqQ a ds as ≡ ℚ.1ℚ
eqQ-one []       zero tt          = refl
eqQ-one (d ∷ ds) zero (zero , bs) = eqQ-one ds zero bs

dgv-one : ∀ ds (a : Qv 1 ds) → dgv 1 ds a ≡ ℚ.1ℚ
dgv-one []       tt       = refl
dgv-one (d ∷ ds) (a , as) = eqQ-one ds a as

copies-one : ∀ {ds} (T : Tensor ds) (x : Index (map (1 ×ₙ_) ds)) → copies 1 T x ≡ T (ty 1 _ x)
copies-one {ds} T x =
  trans (cong (copies 1 T) (nf-eta 1 ds x))
  (trans (copies-nf 1 ds T (qy 1 ds x) (ty 1 ds x))
  (trans (cong (ℚ._* T (ty 1 ds x)) (dgv-one ds (qy 1 ds x))) (QP.*-identityˡ _)))

pfA : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → Pf (map (1 ×ₙ_) (pq (dpx z 0) (dpy z 0))) (map (_^ 0) fs)
pfA end = []
pfA (leg z) = (λ _ → just zero) ∷ pfA z

idxA : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → Index (map (_^ 0) fs)
idxA end = tt
idxA (leg z) = zero , idxA z

gapp-pfA : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) x → gapp (pfA z) x ≡ just (idxA z)
gapp-pfA end tt = refl
gapp-pfA (leg z) (i , is) = trans (cong (consM (just zero)) (gapp-pfA z is)) refl

pfB : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → Pf (map (_^ 0) fs) (map (1 ×ₙ_) (pq (dpx z 0) (dpy z 0)))
pfB end = []
pfB (leg z) = (λ _ → just zero) ∷ pfB z

idxB : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → Index (map (1 ×ₙ_) (pq (dpx z 0) (dpy z 0)))
idxB end = tt
idxB (leg z) = zero , idxB z

gapp-pfB : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) x → gapp (pfB z) x ≡ just (idxB z)
gapp-pfB end tt = refl
gapp-pfB (leg z) (i , is) = trans (cong (consM (just zero)) (gapp-pfB z is)) refl

unit-tgt : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) →
  stage (map (_^ 0) fs) (baseDist z) (power (direct z X X′) 0) ≈ₛ tgt z X X′ 1 0 0
unit-tgt z X X′ =
  (restricts (selMaps (pfA z)) fwdE , SelMaps-selMaps (pfA z)) ,,
  (restricts (selMaps (pfB z)) bwdE , SelMaps-selMaps (pfB z))
  where
  one-one : ∀ x → Pjk z X X′ 0 0 (ty 1 _ x) ≡ ℚ.1ℚ
  one-one x = QP.*-identityˡ _
  fwdE : ∀ x → act (selMaps (pfA z)) (power (direct z X X′) 0) x ≡ copies 1 (Pjk z X X′ 0 0) x
  fwdE x = trans (act-sel (pfA z) _ x) (trans (cong (maybe′ _ 0ℚ) (gapp-pfA z x)) (sym (trans (copies-one _ x) (one-one x))))
  bwdE : ∀ x → act (selMaps (pfB z)) (copies 1 (Pjk z X X′ 0 0)) x ≡ power (direct z X X′) 0 x
  bwdE x = trans (act-sel (pfB z) _ x) (trans (cong (maybe′ _ 0ℚ) (gapp-pfB z x)) (trans (copies-one _ (idxB z)) (one-one (idxB z))))

module Rows {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) where

  Good : ∀ {m} → Vec (Stage ds es) (suc m) → ℕ → ℕ → Set
  Good {zero}  r n j = (head r ≈ₛ tgt z X X′ (choose n j) j 0) × (j ≡ n)
  Good {suc m} r n j = (head r ≈ₛ tgt z X X′ (choose n j) j (suc m)) × Good (tail r) n (suc j)

  -- the head h of a Pascal row of r = t ∷ … is only X′ ⊗ t
  PG : ∀ {m} → Stage ds es → Vec (Stage ds es) (suc (suc m)) → ℕ → ℕ → Set
  PG t (h ∷ rest) n j = (h ≈ₛ kronR X X′ t) × Good rest n j

  head-good : ∀ {m} (t : Stage ds es) (ts : Vec (Stage ds es) m) n j → Good (t ∷ ts) n j → t ≈ₛ tgt z X X′ (choose n j) j m
  head-good t []       n j g = proj₁ g
  head-good t (u ∷ us) n j g = proj₁ g

  ins-good : ∀ {m} (t u : Stage ds es) (v : Vec (Stage ds es) (suc (suc m))) n j →
    t ≈ₛ tgt z X X′ (choose n j) j (suc m) → u ≈ₛ tgt z X X′ (choose n (suc j)) (suc j) m →
    PG u v (suc n) (suc (suc j)) → PG t (ins X X′ t v) (suc n) (suc j)
  ins-good {m} t u (h ∷ rest) n j gt gu (hh , gr) =
    ≈ₛ-refl _ ,
    ≈ₛ-trans (⊕ₛ-cong (kronL-cong X X′ gt) (≈ₛ-trans hh (kronR-cong X X′ gu))) (kron-merge z X X′ (choose n j) (choose n (suc j)) j m) , gr

  last-step : ∀ (t : Stage ds es) n j → t ≈ₛ tgt z X X′ (choose n j) j 0 → j ≡ n →
    kronL X X′ t ≈ₛ tgt z X X′ (choose (suc n) (suc j)) (suc j) 0
  last-step t n .n g refl =
    ≈ₛ-trans (kronL-cong X X′ g)
    (≈ₛ-trans (kronL-tgt z X X′ (choose n n) n 0)
              (tgt-coef z X X′ (sym (choose-diag n)) (suc n) 0))

  pascal-good : ∀ {m} (t : Stage ds es) (ts : Vec (Stage ds es) m) n j → Good (t ∷ ts) n j → PG t (pascal X X′ (t ∷ ts)) (suc n) (suc j)
  pascal-good t []       n j (g , eq) = ≈ₛ-refl _ , last-step t n j g eq , cong suc eq
  pascal-good t (u ∷ us) n j (g , gs) =
    ins-good t u (pascal X X′ (u ∷ us)) n j g (head-good u us n (suc j) gs) (pascal-good u us n (suc j) gs)

  PG→Good : ∀ {m} n (t : Stage ds es) (v : Vec (Stage ds es) (suc (suc m))) →
    t ≈ₛ tgt z X X′ 1 0 m → PG t v (suc n) 1 → Good v (suc n) 0
  PG→Good {m} n t (h ∷ rest) gt (hh , gr) =
    ≈ₛ-trans hh (≈ₛ-trans (kronR-cong X X′ gt) (kronR-tgt z X X′ 1 0 m)) , gr

  good-step : ∀ {m} n (r : Vec (Stage ds es) (suc m)) → Good r n 0 → Good (pascal X X′ r) (suc n) 0
  good-step n (t ∷ ts) g = PG→Good n t (pascal X X′ (t ∷ ts)) (head-good t ts n 0 g) (pascal-good t ts n 0 g)

  row-good : ∀ n → Good (row z X X′ n) n 0
  row-good zero    = unit-tgt z X X′ , refl
  row-good (suc n) = good-step n (row z X X′ n) (row-good n)

  -- the target row  [C(n,j)·X^j ⊗ X′^{m-j}]  from j
  trow : ∀ n m → ℕ → Vec (Stage ds es) (suc m)
  trow n zero    j = tgt z X X′ (choose n j) j 0 ∷ []
  trow n (suc m) j = tgt z X X′ (choose n j) j (suc m) ∷ trow n m (suc j)

  sumV-∷ : ∀ {m} (x : Stage ds es) (v : Vec (Stage ds es) (suc m)) → sumV (x ∷ v) ≈ₛ x ⊕ₛ sumV v
  sumV-∷ x (u ∷ us) = ≈ₛ-refl _

  good-sum : ∀ {m} n j (r : Vec (Stage ds es) (suc m)) → Good r n j → sumV r ≈ₛ sumV (trow n m j)
  good-sum {zero}  n j (t ∷ [])     (g , _)  = g
  good-sum {suc m} n j (t ∷ ts) (g , gs) =
    ≈ₛ-trans (sumV-∷ t ts)
    (≈ₛ-trans (⊕ₛ-cong g (good-sum n (suc j) ts gs))
              (≈ₛ-sym (sumV-∷ (tgt z X X′ (choose n j) j (suc m)) (trow n m (suc j)))))

  -- Gₙ ≈ ⊕ⱼ C(n,j) · X^j ⊗ X′^{n-j}
  G≈copies : ∀ n → G z X X′ n ≈ₛ sumV (trow n n 0)
  G≈copies n = good-sum n 0 (row z X X′ n) (row-good n)
