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
  gapp (pfAsR z₂ z₁ z₄ z₃) (rc z₁ (rc z₂ s t) u) ≡ just (rc z₃ s (rc z₄ t u))
gapp-pfAsR end end end end tt tt tt = refl
gapp-pfAsR (leg {d} {e} z₂) (leg {_} {f} z₁) (leg z₄) (leg z₃) (a , ss) (b , ts) (c , us) =
  trans (cong₂ consM (gasR-combine d e f a b c) (gapp-pfAsR z₂ z₁ z₄ z₃ ss ts us)) refl

gapp-pfAsL : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (s : Index ds) (t : Index es) (u : Index gs) →
  gapp (pfAsL z₂ z₁ z₄ z₃) (rc z₃ s (rc z₄ t u)) ≡ just (rc z₁ (rc z₂ s t) u)
gapp-pfAsL end end end end tt tt tt = refl
gapp-pfAsL (leg {d} {e} z₂) (leg {_} {f} z₁) (leg z₄) (leg z₃) (a , ss) (b , ts) (c , us) =
  trans (cong₂ consM (gasL-combine d e f a b c) (gapp-pfAsL z₂ z₁ z₄ z₃ ss ts us)) refl

-- Entrywise: both bracketings are  X s · (Y t · W u).
kron-assocL : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (X : Tensor ds) (Y : Tensor es) (W : Tensor gs)
  (s : Index ds) (t : Index es) (u : Index gs) →
  kron z₁ (kron z₂ X Y) W (rc z₁ (rc z₂ s t) u) ≡ kron z₃ X (kron z₄ Y W) (rc z₃ s (rc z₄ t u))
kron-assocL z₂ z₁ z₄ z₃ X Y W s t u =
  trans (kron-rc z₁ (kron z₂ X Y) W (rc z₂ s t) u)
  (trans (cong (ℚ._* W u) (kron-rc z₂ X Y s t))
  (trans (QP.*-assoc (X s) (Y t) (W u))
  (trans (cong (X s ℚ.*_) (sym (kron-rc z₄ Y W t u)))
         (sym (kron-rc z₃ X (kron z₄ Y W) s (rc z₄ t u))))))

SelRestricts-kron-assocR : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (X : Tensor ds) (Y : Tensor es) (W : Tensor gs) →
  SelRestricts (kron z₁ (kron z₂ X Y) W) (kron z₃ X (kron z₄ Y W))
SelRestricts-kron-assocR {ds} {es} {gs} z₂ z₁ z₄ z₃ X Y W =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfAsL z₂ z₁ z₄ z₃
  at : ∀ (s : Index ds) (t : Index es) (u : Index gs) →
    act (selMaps pf) (kron z₁ (kron z₂ X Y) W) (rc z₃ s (rc z₄ t u)) ≡ kron z₃ X (kron z₄ Y W) (rc z₃ s (rc z₄ t u))
  at s t u = trans (act-sel pf _ _)
             (trans (cong (maybe′ (kron z₁ (kron z₂ X Y) W) 0ℚ) (gapp-pfAsL z₂ z₁ z₄ z₃ s t u))
                    (kron-assocL z₂ z₁ z₄ z₃ X Y W s t u))
  -- decompose a right-bracketed index
  wit : act (selMaps pf) (kron z₁ (kron z₂ X Y) W) ≈ᵗ kron z₃ X (kron z₄ Y W)
  wit y = trans (cong (act (selMaps pf) _) (sym (rc-unpair z₃ y)))
          (trans (cong (λ q → act (selMaps pf) (kron z₁ (kron z₂ X Y) W) (rc z₃ (proj₁ (unpair z₃ y)) q)) (sym (rc-unpair z₄ (proj₂ (unpair z₃ y)))))
          (trans (at (proj₁ (unpair z₃ y)) (proj₁ (unpair z₄ (proj₂ (unpair z₃ y)))) (proj₂ (unpair z₄ (proj₂ (unpair z₃ y)))))
          (trans (cong (λ q → kron z₃ X (kron z₄ Y W) (rc z₃ (proj₁ (unpair z₃ y)) q)) (rc-unpair z₄ (proj₂ (unpair z₃ y))))
                 (cong (kron z₃ X (kron z₄ Y W)) (rc-unpair z₃ y)))))

SelRestricts-kron-assocL : ∀ {ds es gs fs₁ hs fs₂ hs′} (z₂ : Zip _×ₙ_ ds es fs₁) (z₁ : Zip _×ₙ_ fs₁ gs hs)
  (z₄ : Zip _×ₙ_ es gs fs₂) (z₃ : Zip _×ₙ_ ds fs₂ hs′) (X : Tensor ds) (Y : Tensor es) (W : Tensor gs) →
  SelRestricts (kron z₃ X (kron z₄ Y W)) (kron z₁ (kron z₂ X Y) W)
SelRestricts-kron-assocL {ds} {es} {gs} z₂ z₁ z₄ z₃ X Y W =
  restricts (selMaps pf) wit , SelMaps-selMaps pf
  where
  pf = pfAsR z₂ z₁ z₄ z₃
  at : ∀ (s : Index ds) (t : Index es) (u : Index gs) →
    act (selMaps pf) (kron z₃ X (kron z₄ Y W)) (rc z₁ (rc z₂ s t) u) ≡ kron z₁ (kron z₂ X Y) W (rc z₁ (rc z₂ s t) u)
  at s t u = trans (act-sel pf _ _)
             (trans (cong (maybe′ (kron z₃ X (kron z₄ Y W)) 0ℚ) (gapp-pfAsR z₂ z₁ z₄ z₃ s t u))
                    (sym (kron-assocL z₂ z₁ z₄ z₃ X Y W s t u)))
  wit : act (selMaps pf) (kron z₃ X (kron z₄ Y W)) ≈ᵗ kron z₁ (kron z₂ X Y) W
  wit y = trans (cong (act (selMaps pf) _) (sym (rc-unpair z₁ y)))
          (trans (cong (λ q → act (selMaps pf) (kron z₃ X (kron z₄ Y W)) (rc z₁ q (proj₂ (unpair z₁ y)))) (sym (rc-unpair z₂ (proj₁ (unpair z₁ y)))))
          (trans (at (proj₁ (unpair z₂ (proj₁ (unpair z₁ y)))) (proj₂ (unpair z₂ (proj₁ (unpair z₁ y)))) (proj₂ (unpair z₁ y)))
          (trans (cong (λ q → kron z₁ (kron z₂ X Y) W (rc z₁ q (proj₂ (unpair z₁ y)))) (rc-unpair z₂ (proj₁ (unpair z₁ y))))
                 (cong (kron z₁ (kron z₂ X Y) W) (rc-unpair z₁ y)))))
