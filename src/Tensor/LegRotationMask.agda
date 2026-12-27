{-# OPTIONS --safe --without-K #-}
-- Rotating the last leg of an EPR tensor with marked legs (`Tensor.EPRMask`).
--
-- The mask P on the legs of a tensor on fs = ds ++ [b] rotates to `rotMask s P` = (mark of the last leg, mask of the
-- other legs) on b ∷ ds.  The rotation `rotT` (`Tensor.LegRotation`) of the EPR tensor `EprM P m` is `EprM (rotMask s P) m`:
-- rotating moves the last marked coordinate to the front of the list `marks`, and `allEq` does not depend on a cyclic
-- shift of its list (`allEq-snoc`).  Hence
--   `restricts-rotE`   Restricts T (EprM P m) → Restricts (rotT s T) (EprM (rotMask s P) m),
--   `restricts-unrotE` the converse.
-- No shape is transported: the shape of `EprM P m` is exhibited as `Snoc` by `snocP`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegRotationMask {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; T)
open import Data.Bool.Properties using (∧-assoc; ∧-identityʳ; ∧-zeroʳ)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; subst) renaming (refl to rfl; sym to ≡sym; trans to ≡trans)
open import Tensor.PartitionMask using (Mask)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Tensor.EPRMask R
open import Tensor.LegRotation R

------------------------------------------------------------------------
-- Masks

lastB : ∀ {fs ds b} → Snoc fs ds b → Mask fs → Bool
lastB here      (x , _) = x
lastB (there s) (_ , P) = lastB s P

initP : ∀ {fs ds b} (s : Snoc fs ds b) → Mask fs → Mask ds
initP here      _       = tt
initP (there s) (x , P) = x , initP s P

rotMask : ∀ {fs ds b} → Snoc fs ds b → Mask fs → Mask (b ∷ ds)
rotMask s P = lastB s P , initP s P

snocP : ∀ {fs ds b} (s : Snoc fs ds b) (P : Mask fs) (m : ℕ) →
  Snoc (Pshape fs P m) (Pshape ds (initP s P) m) (if lastB s P then m else 1)
snocP here      (x , tt) m = here
snocP (there s) (x , P)  m = there (snocP s P m)

------------------------------------------------------------------------
-- allEq is invariant under moving the last element to the front

eqAll : ℕ → List ℕ → Bool
eqAll z []       = true
eqAll z (y ∷ ys) = (z ≡ᵇ y) ∧ eqAll z ys

private
  beq⇒≡ : ∀ {x y} → (x ≡ᵇ y) ≡ true → x ≡ y
  beq⇒≡ {x} {y} e = ≡ᵇ⇒≡ x y (subst T (≡sym e) tt)

  absurd : ∀ {A : Set} → false ≡ true → A
  absurd ()

  ≡ᵇ-refl : ∀ z → (z ≡ᵇ z) ≡ true
  ≡ᵇ-refl zero    = rfl
  ≡ᵇ-refl (suc z) = ≡ᵇ-refl z

-- A list is `allEq` iff all its entries equal the head.
beq-sym : ∀ {x z} → (x ≡ᵇ z) ≡ true → (z ≡ᵇ x) ≡ true
beq-sym {x} {z} e = subst (λ w → (z ≡ᵇ w) ≡ true) (≡sym (beq⇒≡ {x} {z} e)) (≡ᵇ-refl z)

allEq-eqAll : ∀ x xs → allEq (x ∷ xs) ≡ eqAll x xs
allEq-eqAll x []       = rfl
allEq-eqAll x (y ∷ ys) = aux (x ≡ᵇ y) rfl (allEq-eqAll y ys)
  where
  aux : ∀ c → (x ≡ᵇ y) ≡ c → allEq (y ∷ ys) ≡ eqAll y ys → (c ∧ allEq (y ∷ ys)) ≡ (c ∧ eqAll x ys)
  aux false _ _  = rfl
  aux true  e ih with beq⇒≡ {x} {y} e
  ... | rfl = ih

eqAll-snoc : ∀ x xs z → eqAll x (xs ++ z ∷ []) ≡ (eqAll x xs ∧ (x ≡ᵇ z))
eqAll-snoc x []       z = ∧-identityʳ (x ≡ᵇ z)
eqAll-snoc x (y ∷ ys) z = ≡trans (cong ((x ≡ᵇ y) ∧_) (eqAll-snoc x ys z)) (≡sym (∧-assoc (x ≡ᵇ y) (eqAll x ys) (x ≡ᵇ z)))

private
  swap-end : ∀ x z ys → (eqAll x ys ∧ (x ≡ᵇ z)) ≡ ((z ≡ᵇ x) ∧ eqAll z ys)
  swap-end x z ys = go (x ≡ᵇ z) rfl (z ≡ᵇ x) rfl
    where
    go : ∀ c → (x ≡ᵇ z) ≡ c → ∀ d → (z ≡ᵇ x) ≡ d → (eqAll x ys ∧ c) ≡ (d ∧ eqAll z ys)
    go true  e true  e′ = subst (λ w → (eqAll x ys ∧ true) ≡ eqAll w ys) (beq⇒≡ {x} {z} e) (∧-identityʳ (eqAll x ys))
    go true  e false e′ = absurd (≡trans (≡sym e′) (beq-sym {x} {z} e))
    go false e true  e′ = absurd (≡trans (≡sym e) (beq-sym {z} {x} e′))
    go false e false e′ = ∧-zeroʳ (eqAll x ys)

-- Moving the last element to the front does not change allEq.
allEq-snoc : ∀ xs z → allEq (xs ++ z ∷ []) ≡ allEq (z ∷ xs)
allEq-snoc []        z = rfl
allEq-snoc (x ∷ xs)  z = ≡trans (allEq-eqAll x (xs ++ z ∷ []))
  (≡trans (eqAll-snoc x xs z) (≡trans (swap-end x z xs) (≡sym (allEq-eqAll z (x ∷ xs)))))

------------------------------------------------------------------------
-- Marked coordinates of a rotated index

mk : Bool → ∀ {n} → Fin n → List ℕ
mk true  k = toℕ k ∷ []
mk false _ = []

marks-cons : ∀ {d ds m} (β : Bool) (Q : Mask ds) (k : Fin (if β then m else 1)) (x : Index (Pshape ds Q m)) →
  marks {d ∷ ds} {m} (β , Q) (k , x) ≡ mk β k ++ marks {m = m} Q x
marks-cons true  Q k x = rfl
marks-cons false Q k x = rfl

marks-snoc : ∀ {fs ds b m} (s : Snoc fs ds b) (P : Mask fs) (x : Index (Pshape ds (initP s P) m))
  (k : Fin (if lastB s P then m else 1)) →
  marks {fs} {m} P (snocIx (snocP s P m) x k) ≡ marks {ds} {m} (initP s P) x ++ mk (lastB s P) k
marks-snoc here      (true  , tt) tt k = rfl
marks-snoc here      (false , tt) tt k = rfl
marks-snoc (there s) (true  , P)  (i , x) k = cong (toℕ i ∷_) (marks-snoc s P x k)
marks-snoc (there s) (false , P)  (i , x) k = marks-snoc s P x k

allEq-mk : ∀ (β : Bool) {n} (k : Fin n) xs → allEq (xs ++ mk β k) ≡ allEq (mk β k ++ xs)
allEq-mk true  k xs = allEq-snoc xs (toℕ k)
allEq-mk false k xs = cong allEq (++-identityʳ xs)

------------------------------------------------------------------------
-- The EPR tensor

eprM-rot : ∀ {fs ds b} (s : Snoc fs ds b) (P : Mask fs) (m : ℕ) →
  rotT (snocP s P m) (EprM P m) ≈ᵗ EprM (rotMask s P) m
eprM-rot {fs} {ds} {b} s P m (k , x) = reflexive (cong (λ v → if v then 1# else 0#) e)
  where
  e : allEq (marks {fs} {m} P (snocIx (snocP s P m) x k)) ≡ allEq (marks {b ∷ ds} {m} (rotMask s P) (k , x))
  e = ≡trans (cong allEq (marks-snoc s P x k))
        (≡trans (allEq-mk (lastB s P) k (marks {ds} {m} (initP s P) x))
                (cong allEq (≡sym (marks-cons {b} {ds} {m} (lastB s P) (initP s P) k x))))

restricts-rotE : ∀ {fs ds b} (s : Snoc fs ds b) (P : Mask fs) (m : ℕ) {T : Tensor fs} →
  Restricts T (EprM P m) → Restricts (rotT s T) (EprM (rotMask s P) m)
restricts-rotE s P m r = restricts-congʳ (eprM-rot s P m) (restricts-rot (snocP s P m) s r)

restricts-unrotE : ∀ {fs ds b} (s : Snoc fs ds b) (P : Mask fs) (m : ℕ) {T : Tensor fs} →
  Restricts (rotT s T) (EprM (rotMask s P) m) → Restricts T (EprM P m)
restricts-unrotE s P m r =
  restricts-unrot (snocP s P m) s (restricts-congʳ (λ y → sym (eprM-rot s P m y)) r)
