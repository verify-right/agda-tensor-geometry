{-# OPTIONS --safe --without-K #-}
-- Positions and pair masks under rotation of the last leg.
--
-- For `s : Snoc fs ds b` (fs = ds ++ [b]) the rotation `rotT s` of `Tensor.LegRotation` moves the last leg to the front.
-- On positions this is
--   rotPos s : Fin |fs| → Fin (1 + |ds|)    the last position goes to 0 and the position of a leg of ds is shifted by one,
-- defined by recursion on s with the helper `bump`.  The pair mask of two legs is the union of two single-leg masks
-- (`pairF-or`), and the rotation of masks `rotMask` commutes with unions and sends the single leg i to the single leg `rotPos s i`
-- (`rot-unit`), so
--   `rot-pairF`  rotMask s (pairF fs i j) ≡ pairF (b ∷ ds) (rotPos s i) (rotPos s j).
-- Products over positions are rotation invariant: `∏-rot`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegRotationPairs {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Base as ℕ
open import Data.Nat.Properties using (*-comm; *-assoc)
open import Data.Bool.Base using (Bool; true; false; _∨_; not)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegRotation R using (Snoc; here; there)
open import Tensor.LegRotationMask R using (lastB; initP; rotMask)
open import Tensor.EPRPairF R using (pairF)
open import Arithmetic.FinProductPower using (∏)

------------------------------------------------------------------------
-- Unions of masks

orMask : ∀ fs → Mask fs → Mask fs → Mask fs
orMask []       _        _        = tt
orMask (d ∷ fs) (a , P)  (c , Q)  = (a ∨ c) , orMask fs P Q

or-no : ∀ fs → orMask fs (noMask fs) (noMask fs) ≡ noMask fs
or-no []       = refl
or-no (d ∷ fs) = cong (false ,_) (or-no fs)

or-no-left : ∀ fs (P : Mask fs) → orMask fs (noMask fs) P ≡ P
or-no-left []       _        = refl
or-no-left (d ∷ fs) (a , P)  = cong (a ,_) (or-no-left fs P)

or-no-right : ∀ fs (P : Mask fs) → orMask fs P (noMask fs) ≡ P
or-no-right []       _        = refl
or-no-right (d ∷ fs) (true  , P)  = cong (true ,_) (or-no-right fs P)
or-no-right (d ∷ fs) (false , P)  = cong (false ,_) (or-no-right fs P)

pairF-or : ∀ fs (i j : Fin (length fs)) → pairF fs i j ≡ orMask fs (unitMask fs i) (unitMask fs j)
pairF-or []       ()
pairF-or (d ∷ fs) zero    zero    = cong (true ,_) (sym (or-no fs))
pairF-or (d ∷ fs) zero    (suc j) = cong (true ,_) (sym (or-no-left fs (unitMask fs j)))
pairF-or (d ∷ fs) (suc i) zero    = cong (true ,_) (sym (or-no-right fs (unitMask fs i)))
pairF-or (d ∷ fs) (suc i) (suc j) = cong (false ,_) (pairF-or fs i j)

------------------------------------------------------------------------
-- Rotation of positions

lastPos : ∀ {fs ds b} → Snoc fs ds b → Fin (length fs)
lastPos here      = zero
lastPos (there s) = suc (lastPos s)

initPos : ∀ {fs ds b} → Snoc fs ds b → Fin (length ds) → Fin (length fs)
initPos here      ()
initPos (there s) zero    = zero
initPos (there s) (suc p) = suc (initPos s p)

bump : ∀ {n} → Fin (ℕ.suc n) → Fin (ℕ.suc (ℕ.suc n))
bump zero    = zero
bump (suc r) = suc (suc r)

rotPos : ∀ {fs ds b} → Snoc fs ds b → Fin (length fs) → Fin (ℕ.suc (length ds))
rotPos here      zero    = zero
rotPos (there s) zero    = suc zero
rotPos (there s) (suc p) = bump (rotPos s p)

rotPos-last : ∀ {fs ds b} (s : Snoc fs ds b) → rotPos s (lastPos s) ≡ zero
rotPos-last here      = refl
rotPos-last (there s) = cong bump (rotPos-last s)

rotPos-init : ∀ {fs ds b} (s : Snoc fs ds b) (p : Fin (length ds)) → rotPos s (initPos s p) ≡ suc p
rotPos-init here      ()
rotPos-init (there s) zero    = refl
rotPos-init (there s) (suc p) = cong bump (rotPos-init s p)

∏-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → ∏ f ≡ ∏ g
∏-cong {ℕ.zero}  h = refl
∏-cong {ℕ.suc n} h = cong₂ _*_ (h zero) (∏-cong (λ i → h (suc i)))

∏-snoc : ∀ {fs ds b} (s : Snoc fs ds b) (f : Fin (length fs) → ℕ) → ∏ f ≡ f (lastPos s) * ∏ (f ∘ initPos s)
∏-snoc here      f = refl
∏-snoc (there s) f = trans (cong (f zero *_) (∏-snoc s (f ∘ suc))) (swap (f zero) (f (suc (lastPos s))) (∏ (f ∘ suc ∘ initPos s)))
  where
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap a b c = trans (sym (*-assoc a b c)) (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))

-- The product over the rotated positions.
∏-rot : ∀ {fs ds b} (s : Snoc fs ds b) (h : Fin (ℕ.suc (length ds)) → ℕ) → ∏ (h ∘ rotPos s) ≡ ∏ h
∏-rot s h = trans (∏-snoc s (h ∘ rotPos s))
  (cong₂ _*_ (cong h (rotPos-last s)) (∏-cong (λ p → cong h (rotPos-init s p))))

------------------------------------------------------------------------
-- Rotation of masks

lastB-no : ∀ {fs ds b} (s : Snoc fs ds b) → lastB s (noMask fs) ≡ false
lastB-no here      = refl
lastB-no (there s) = lastB-no s

initP-no : ∀ {fs ds b} (s : Snoc fs ds b) → initP s (noMask fs) ≡ noMask ds
initP-no here      = refl
initP-no (there s) = cong (false ,_) (initP-no s)

rot-or : ∀ {fs ds b} (s : Snoc fs ds b) (P Q : Mask fs) → rotMask s (orMask fs P Q) ≡ orMask (b ∷ ds) (rotMask s P) (rotMask s Q)
rot-or here      (x , tt) (y , tt) = refl
rot-or (there s) (a , P)  (c , Q)  = cong₂ _,_ (cong proj₁ ih) (cong₂ _,_ refl (cong proj₂ ih))
  where ih = rot-or s P Q

private
  bump-unit : ∀ {d ds b} (r : Fin (ℕ.suc (length ds))) (x : Bool) (U : Mask ds) →
    (x , U) ≡ unitMask (b ∷ ds) r → (x , (false , U)) ≡ unitMask (b ∷ d ∷ ds) (bump r)
  bump-unit zero    x U e = cong₂ _,_ (cong proj₁ e) (cong₂ _,_ refl (cong proj₂ e))
  bump-unit (suc r) x U e = cong₂ _,_ (cong proj₁ e) (cong₂ _,_ refl (cong proj₂ e))

rot-unit : ∀ {fs ds b} (s : Snoc fs ds b) (i : Fin (length fs)) → rotMask s (unitMask fs i) ≡ unitMask (b ∷ ds) (rotPos s i)
rot-unit here      zero    = refl
rot-unit (there s) zero    = cong₂ _,_ (lastB-no s) (cong₂ _,_ refl (initP-no s))
rot-unit (there s) (suc i) = bump-unit (rotPos s i) _ _ (rot-unit s i)

rot-pairF : ∀ {fs ds b} (s : Snoc fs ds b) (i j : Fin (length fs)) →
  rotMask s (pairF fs i j) ≡ pairF (b ∷ ds) (rotPos s i) (rotPos s j)
rot-pairF {fs} {ds} {b} s i j =
  trans (cong (rotMask s) (pairF-or fs i j))
  (trans (rot-or s (unitMask fs i) (unitMask fs j))
  (trans (cong₂ (orMask (b ∷ ds)) (rot-unit s i) (rot-unit s j))
         (sym (pairF-or (b ∷ ds) (rotPos s i) (rotPos s j)))))
