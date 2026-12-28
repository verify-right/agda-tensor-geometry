{-# OPTIONS --safe --without-K #-}
-- Commutativity of the Kronecker product as a selector restriction:
--     SelRestricts (kron z X Y) (kron z′ Y X)
-- The leg sizes d·e and e·d differ propositionally, so the index map is explicit:
-- on one leg it is the total map  x ↦ combine (snd (remQuot x)) (fst (remQuot x)).
module Arithmetic.DyadicRestrictionKronComm where

open import Data.Nat.Base as ℕ using (ℕ) renaming (_*_ to _×ₙ_)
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
open import Arithmetic.DyadicRestrictionPowerDirect using (consM-map)
open import Arithmetic.DyadicRestrictionCopiesKron using (Qv; nf; dgv; eqQ; copies-nf)
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (sel-entry)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; pairIx; pairIx-unpair; module Ops)
open Ops CS using (kron; kron-pairIx)

-- One leg: swap the two factors of the combined index.
gsw : ∀ d e → Fin (e ×ₙ d) → Maybe (Fin (d ×ₙ e))
gsw d e x = just (combine (proj₂ (remQuot {e} d x)) (proj₁ (remQuot {e} d x)))

pfSw : ∀ {ds es fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ es ds fs′ → Pf fs′ fs
pfSw end end = []
pfSw (leg {d} {e} z) (leg z′) = gsw d e ∷ pfSw z z′

gsw-combine : ∀ d e (b : Fin e) (a : Fin d) → gsw d e (combine b a) ≡ just (combine a b)
gsw-combine d e b a = cong (λ r → just (combine (proj₂ r) (proj₁ r))) (FP.remQuot-combine {e} {d} b a)

gapp-pfSw : ∀ {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ es ds fs′) (s : Index ds) (t : Index es) →
  gapp (pfSw z z′) (pairIx z′ t s) ≡ just (pairIx z s t)
gapp-pfSw end end tt tt = refl
gapp-pfSw (leg {d} {e} z) (leg z′) (a , ss) (b , ts) =
  trans (cong₂ consM (gsw-combine d e b a) (gapp-pfSw z z′ ss ts)) refl

SelRestricts-kron-comm : ∀ {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ es ds fs′)
  (X : Tensor ds) (Y : Tensor es) → SelRestricts (kron z X Y) (kron z′ Y X)
SelRestricts-kron-comm z z′ X Y =
  restricts (selMaps (pfSw z z′)) wit , SelMaps-selMaps (pfSw z z′)
  where
  at : ∀ (t : Index _) (s : Index _) →
    act (selMaps (pfSw z z′)) (kron z X Y) (pairIx z′ t s) ≡ kron z′ Y X (pairIx z′ t s)
  at t s = trans (act-sel (pfSw z z′) _ (pairIx z′ t s))
           (trans (cong (maybe′ (kron z X Y) 0ℚ) (gapp-pfSw z z′ s t))
           (trans (kron-pairIx z X Y s t)
           (trans (QP.*-comm (X s) (Y t))
                  (sym (kron-pairIx z′ Y X t s)))))
  wit : act (selMaps (pfSw z z′)) (kron z X Y) ≈ᵗ kron z′ Y X
  wit y = trans (cong (act (selMaps (pfSw z z′)) (kron z X Y)) (sym (pairIx-unpair z′ y)))
          (trans (at (proj₁ (unpair z′ y)) (proj₂ (unpair z′ y)))
                 (cong (kron z′ Y X) (pairIx-unpair z′ y)))

------------------------------------------------------------------------
-- Associativity.  Left bracketing  (X ⊗ Y) ⊗ W  and right bracketing  X ⊗ (Y ⊗ W).

-- Left → right: on one leg, ((a,b),c) ↦ (a,(b,c)).
gasR : ∀ d e f → Fin ((d ×ₙ e) ×ₙ f) → Maybe (Fin (d ×ₙ (e ×ₙ f)))
gasR d e f x =
  just (combine (proj₁ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f x))))
                (combine (proj₂ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f x)))) (proj₂ (remQuot {d ×ₙ e} f x))))

-- Right → left.
gasL : ∀ d e f → Fin (d ×ₙ (e ×ₙ f)) → Maybe (Fin ((d ×ₙ e) ×ₙ f))
gasL d e f x =
  just (combine (combine (proj₁ (remQuot {d} (e ×ₙ f) x)) (proj₁ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) x)))))
                (proj₂ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) x)))))

gasR-combine : ∀ d e f (a : Fin d) (b : Fin e) (c : Fin f) →
  gasR d e f (combine (combine a b) c) ≡ just (combine a (combine b c))
gasR-combine d e f a b c =
  trans (cong (λ r → just (combine (proj₁ (remQuot {d} e (proj₁ r))) (combine (proj₂ (remQuot {d} e (proj₁ r))) (proj₂ r))))
              (FP.remQuot-combine {d ×ₙ e} {f} (combine a b) c))
        (cong (λ r → just (combine (proj₁ r) (combine (proj₂ r) c))) (FP.remQuot-combine {d} {e} a b))

gasL-combine : ∀ d e f (a : Fin d) (b : Fin e) (c : Fin f) →
  gasL d e f (combine a (combine b c)) ≡ just (combine (combine a b) c)
gasL-combine d e f a b c =
  trans (cong (λ r → just (combine (combine (proj₁ r) (proj₁ (remQuot {e} f (proj₂ r)))) (proj₂ (remQuot {e} f (proj₂ r)))))
              (FP.remQuot-combine {d} {e ×ₙ f} a (combine b c)))
        (cong (λ r → just (combine (combine a (proj₁ r)) (proj₂ r))) (FP.remQuot-combine {e} {f} b c))

-- Zips of the two bracketings.
pfAsR : ∀ {ds es gs fs₁ hs fs₂ hs′} → Zip _×ₙ_ ds es fs₁ → Zip _×ₙ_ fs₁ gs hs →
  Zip _×ₙ_ es gs fs₂ → Zip _×ₙ_ ds fs₂ hs′ → Pf hs hs′
pfAsR end end end end = []
pfAsR (leg {d} {e} z₂) (leg {_} {f} z₁) (leg z₄) (leg z₃) = gasR d e f ∷ pfAsR z₂ z₁ z₄ z₃

pfAsL : ∀ {ds es gs fs₁ hs fs₂ hs′} → Zip _×ₙ_ ds es fs₁ → Zip _×ₙ_ fs₁ gs hs →
  Zip _×ₙ_ es gs fs₂ → Zip _×ₙ_ ds fs₂ hs′ → Pf hs′ hs
pfAsL end end end end = []
pfAsL (leg {d} {e} z₂) (leg {_} {f} z₁) (leg z₄) (leg z₃) = gasL d e f ∷ pfAsL z₂ z₁ z₄ z₃

gapp-pfAsR : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (s : Index ds) (t : Index es) (u : Index gs) →
  gapp (pfAsR z₂ z₁ z₄ z₃) (pairIx z₁ (pairIx z₂ s t) u) ≡ just (pairIx z₃ s (pairIx z₄ t u))
gapp-pfAsR end end end end tt tt tt = refl
gapp-pfAsR (leg {d} {e} z₂) (leg {_} {f} z₁) (leg z₄) (leg z₃) (a , ss) (b , ts) (c , us) =
  trans (cong₂ consM (gasR-combine d e f a b c) (gapp-pfAsR z₂ z₁ z₄ z₃ ss ts us)) refl

gapp-pfAsL : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (s : Index ds) (t : Index es) (u : Index gs) →
  gapp (pfAsL z₂ z₁ z₄ z₃) (pairIx z₃ s (pairIx z₄ t u)) ≡ just (pairIx z₁ (pairIx z₂ s t) u)
gapp-pfAsL end end end end tt tt tt = refl
gapp-pfAsL (leg {d} {e} z₂) (leg {_} {f} z₁) (leg z₄) (leg z₃) (a , ss) (b , ts) (c , us) =
  trans (cong₂ consM (gasL-combine d e f a b c) (gapp-pfAsL z₂ z₁ z₄ z₃ ss ts us)) refl

-- Entrywise: both bracketings are  X s · (Y t · W u).
kron-assocL : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (X : Tensor ds) (Y : Tensor es) (W : Tensor gs)
  (s : Index ds) (t : Index es) (u : Index gs) →
  kron z₁ (kron z₂ X Y) W (pairIx z₁ (pairIx z₂ s t) u) ≡ kron z₃ X (kron z₄ Y W) (pairIx z₃ s (pairIx z₄ t u))
kron-assocL z₂ z₁ z₄ z₃ X Y W s t u =
  trans (kron-pairIx z₁ (kron z₂ X Y) W (pairIx z₂ s t) u)
  (trans (cong (ℚ._* W u) (kron-pairIx z₂ X Y s t))
  (trans (QP.*-assoc (X s) (Y t) (W u))
  (trans (cong (X s ℚ.*_) (sym (kron-pairIx z₄ Y W t u)))
         (sym (kron-pairIx z₃ X (kron z₄ Y W) s (pairIx z₄ t u))))))

SelRestricts-kron-assocR : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (X : Tensor ds) (Y : Tensor es) (W : Tensor gs) →
  SelRestricts (kron z₁ (kron z₂ X Y) W) (kron z₃ X (kron z₄ Y W))
SelRestricts-kron-assocR {ds} {es} {gs} z₂ z₁ z₄ z₃ X Y W =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfAsL z₂ z₁ z₄ z₃
  at : ∀ (s : Index ds) (t : Index es) (u : Index gs) →
    act (selMaps pf) (kron z₁ (kron z₂ X Y) W) (pairIx z₃ s (pairIx z₄ t u)) ≡ kron z₃ X (kron z₄ Y W) (pairIx z₃ s (pairIx z₄ t u))
  at s t u = trans (act-sel pf _ _)
             (trans (cong (maybe′ (kron z₁ (kron z₂ X Y) W) 0ℚ) (gapp-pfAsL z₂ z₁ z₄ z₃ s t u))
                    (kron-assocL z₂ z₁ z₄ z₃ X Y W s t u))
  -- decompose a right-bracketed index
  wit : act (selMaps pf) (kron z₁ (kron z₂ X Y) W) ≈ᵗ kron z₃ X (kron z₄ Y W)
  wit y = trans (cong (act (selMaps pf) _) (sym (pairIx-unpair z₃ y)))
          (trans (cong (λ q → act (selMaps pf) (kron z₁ (kron z₂ X Y) W) (pairIx z₃ (proj₁ (unpair z₃ y)) q)) (sym (pairIx-unpair z₄ (proj₂ (unpair z₃ y)))))
          (trans (at (proj₁ (unpair z₃ y)) (proj₁ (unpair z₄ (proj₂ (unpair z₃ y)))) (proj₂ (unpair z₄ (proj₂ (unpair z₃ y)))))
          (trans (cong (λ q → kron z₃ X (kron z₄ Y W) (pairIx z₃ (proj₁ (unpair z₃ y)) q)) (pairIx-unpair z₄ (proj₂ (unpair z₃ y))))
                 (cong (kron z₃ X (kron z₄ Y W)) (pairIx-unpair z₃ y)))))

SelRestricts-kron-assocL : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (X : Tensor ds) (Y : Tensor es) (W : Tensor gs) →
  SelRestricts (kron z₃ X (kron z₄ Y W)) (kron z₁ (kron z₂ X Y) W)
SelRestricts-kron-assocL {ds} {es} {gs} z₂ z₁ z₄ z₃ X Y W =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfAsR z₂ z₁ z₄ z₃
  at : ∀ (s : Index ds) (t : Index es) (u : Index gs) →
    act (selMaps pf) (kron z₃ X (kron z₄ Y W)) (pairIx z₁ (pairIx z₂ s t) u) ≡ kron z₁ (kron z₂ X Y) W (pairIx z₁ (pairIx z₂ s t) u)
  at s t u = trans (act-sel pf _ _)
             (trans (cong (maybe′ (kron z₃ X (kron z₄ Y W)) 0ℚ) (gapp-pfAsR z₂ z₁ z₄ z₃ s t u))
                    (sym (kron-assocL z₂ z₁ z₄ z₃ X Y W s t u)))
  wit : act (selMaps pf) (kron z₃ X (kron z₄ Y W)) ≈ᵗ kron z₁ (kron z₂ X Y) W
  wit y = trans (cong (act (selMaps pf) _) (sym (pairIx-unpair z₁ y)))
          (trans (cong (λ q → act (selMaps pf) (kron z₃ X (kron z₄ Y W)) (pairIx z₁ q (proj₂ (unpair z₁ y)))) (sym (pairIx-unpair z₂ (proj₁ (unpair z₁ y)))))
          (trans (at (proj₁ (unpair z₂ (proj₁ (unpair z₁ y)))) (proj₂ (unpair z₂ (proj₁ (unpair z₁ y)))) (proj₂ (unpair z₁ y)))
          (trans (cong (λ q → kron z₁ (kron z₂ X Y) W (pairIx z₁ q (proj₂ (unpair z₁ y)))) (pairIx-unpair z₂ (proj₁ (unpair z₁ y))))
                 (cong (kron z₁ (kron z₂ X Y) W) (pairIx-unpair z₁ y)))))

------------------------------------------------------------------------
-- Copies on the right:  copies m (X ⊗ Y)  ⪰  X ⊗ copies m Y.
-- Index (s , (a , t)) of the target, with block number a, becomes (a , (s , t)) of the source.

-- the block numbers are those of the second factor
qz : ∀ {m ds es fs} → Zip _×ₙ_ ds es fs → Qv m es → Qv m fs
qz end tt = tt
qz (leg z) (a , as) = a , qz z as

eqQ-qz : ∀ {m ds es fs} (z : Zip _×ₙ_ ds es fs) (c : Fin m) (as : Qv m es) → eqQ c fs (qz z as) ≡ eqQ c es as
eqQ-qz end c tt = refl
eqQ-qz (leg z) c (a , as) = cong (λ r → Arithmetic.DyadicRestrictionCopiesKron.ite (c FP.≟ a) r 0ℚ) (eqQ-qz z c as)

dgv-qz : ∀ {m ds es fs} (z : Zip _×ₙ_ ds es fs) (as : Qv m es) → dgv m fs (qz z as) ≡ dgv m es as
dgv-qz end tt = refl
dgv-qz (leg z) (a , as) = eqQ-qz z a as

-- decomposition of an index of `copies m`
qy : ∀ m es → Index (map (m ×ₙ_) es) → Qv m es
qy m [] tt = tt
qy m (e ∷ es) (i , is) = proj₁ (remQuot {m} e i) , qy m es is

ty : ∀ m es → Index (map (m ×ₙ_) es) → Index es
ty m [] tt = tt
ty m (e ∷ es) (i , is) = proj₂ (remQuot {m} e i) , ty m es is

nf-eta : ∀ m es (y : Index (map (m ×ₙ_) es)) → y ≡ nf m es (qy m es y) (ty m es y)
nf-eta m [] tt = refl
nf-eta m (e ∷ es) (i , is) = cong₂ _,_ (sym (FP.combine-remQuot {m} e i)) (nf-eta m es is)

gcr : ∀ m d e → Fin (d ×ₙ (m ×ₙ e)) → Maybe (Fin (m ×ₙ (d ×ₙ e)))
gcr m d e i =
  just (combine (proj₁ (remQuot {m} e (proj₂ (remQuot {d} (m ×ₙ e) i))))
                (combine (proj₁ (remQuot {d} (m ×ₙ e) i)) (proj₂ (remQuot {m} e (proj₂ (remQuot {d} (m ×ₙ e) i))))))

gcr-combine : ∀ m d e (s : Fin d) (a : Fin m) (t : Fin e) → gcr m d e (combine s (combine a t)) ≡ just (combine a (combine s t))
gcr-combine m d e s a t =
  trans (cong (λ r → just (combine (proj₁ (remQuot {m} e (proj₂ r))) (combine (proj₁ r) (proj₂ (remQuot {m} e (proj₂ r))))))
              (FP.remQuot-combine {d} {m ×ₙ e} s (combine a t)))
        (cong (λ r → just (combine (proj₁ r) (combine s (proj₂ r)))) (FP.remQuot-combine {m} {e} a t))

pfCr : ∀ m {ds es fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ ds (map (m ×ₙ_) es) fs′ → Pf fs′ (map (m ×ₙ_) fs)
pfCr m end end = []
pfCr m (leg {d} {e} z) (leg z′) = gcr m d e ∷ pfCr m z z′

gapp-pfCr : ∀ m {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds (map (m ×ₙ_) es) fs′)
  (s : Index ds) (a : Qv m es) (t : Index es) →
  gapp (pfCr m z z′) (pairIx z′ s (nf m es a t)) ≡ just (nf m fs (qz z a) (pairIx z s t))
gapp-pfCr m end end tt tt tt = refl
gapp-pfCr m (leg {d} {e} z) (leg z′) (s , ss) (a , as) (t , ts) =
  trans (cong₂ consM (gcr-combine m d e s a t) (gapp-pfCr m z z′ ss as ts)) refl

private
  comm-assoc : ∀ x y z → x ℚ.* (y ℚ.* z) ≡ y ℚ.* (x ℚ.* z)
  comm-assoc x y z = trans (sym (QP.*-assoc x y z)) (trans (cong (ℚ._* z) (QP.*-comm x y)) (QP.*-assoc y x z))

SelRestricts-copies-kron-right : ∀ m {ds es fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds (map (m ×ₙ_) es) fs′)
  (X : Tensor ds) (Y : Tensor es) → SelRestricts (copies m (kron z X Y)) (kron z′ X (copies m Y))
SelRestricts-copies-kron-right m {ds} {es} {fs} z z′ X Y =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfCr m z z′
  at : ∀ (s : Index ds) (a : Qv m es) (t : Index es) →
    act (selMaps pf) (copies m (kron z X Y)) (pairIx z′ s (nf m es a t)) ≡ kron z′ X (copies m Y) (pairIx z′ s (nf m es a t))
  at s a t =
    trans (act-sel pf _ _)
    (trans (cong (maybe′ (copies m (kron z X Y)) 0ℚ) (gapp-pfCr m z z′ s a t))
    (trans (copies-nf m fs (kron z X Y) (qz z a) (pairIx z s t))
    (trans (cong₂ ℚ._*_ (dgv-qz z a) (kron-pairIx z X Y s t))
    (trans (sym (comm-assoc (X s) (dgv m es a) (Y t)))
    (trans (cong (X s ℚ.*_) (sym (copies-nf m es Y a t)))
           (sym (kron-pairIx z′ X (copies m Y) s (nf m es a t))))))))
  wit : act (selMaps pf) (copies m (kron z X Y)) ≈ᵗ kron z′ X (copies m Y)
  wit x =
    trans (cong (act (selMaps pf) _) (sym (pairIx-unpair z′ x)))
    (trans (cong (λ q → act (selMaps pf) (copies m (kron z X Y)) (pairIx z′ (proj₁ (unpair z′ x)) q)) (nf-eta m es (proj₂ (unpair z′ x))))
    (trans (at (proj₁ (unpair z′ x)) (qy m es (proj₂ (unpair z′ x))) (ty m es (proj₂ (unpair z′ x))))
    (trans (cong (λ q → kron z′ X (copies m Y) (pairIx z′ (proj₁ (unpair z′ x)) q)) (sym (nf-eta m es (proj₂ (unpair z′ x)))))
           (cong (kron z′ X (copies m Y)) (pairIx-unpair z′ x)))))
