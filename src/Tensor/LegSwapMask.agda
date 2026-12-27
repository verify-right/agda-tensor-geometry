{-# OPTIONS --safe --without-K #-}
-- Exchanging two adjacent legs of an EPR tensor with marked legs (`Tensor.EPRMask`).
--
-- The mask P of a tensor on fs exchanges to `swapMask s P`, the mask on gs with the two flags exchanged.  The exchange
-- `swapT` (`Tensor.LegSwap`) of the EPR tensor `EprM P m` is `EprM (swapMask s P) m`: exchanging two legs exchanges two
-- entries of the list `marks`, and `allEq` does not depend on the order of its list (`allEq-swap`).  Hence
--   `restricts-swapE`   Restricts T (EprM P m) → Restricts (swapT s T) (EprM (swapMask s P) m),
--   `restricts-unswapE` the converse.
-- No shape is transported: the shape of `EprM P m` is exhibited as a `Swap` by `swapS`.
-- Same method as `Tensor.LegRotationMask`, which moves the last mark to the front.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegSwapMask {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; T)
open import Data.Bool.Properties using (∧-assoc)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; subst) renaming (refl to rfl; sym to ≡sym; trans to ≡trans)
open import Tensor.PartitionMask using (Mask)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Tensor.EPRMask R using (Pshape; marks; allEq; EprM)
open import Tensor.LegRotationMask R using (eqAll; allEq-eqAll)
open import Tensor.LegSwap R

------------------------------------------------------------------------
-- Masks

swapMask : ∀ {p fs gs} → Swap p fs gs → Mask fs → Mask gs
swapMask here      (a , b , P) = b , a , P
swapMask (there s) (x , P)     = x , swapMask s P

swapS : ∀ {p fs gs} (s : Swap p fs gs) (P : Mask fs) (m : ℕ) → Swap p (Pshape fs P m) (Pshape gs (swapMask s P) m)
swapS here      (a , b , P) m = here
swapS (there s) (x , P)     m = there (swapS s P m)

------------------------------------------------------------------------
-- allEq does not depend on the order of its list

private
  beq-comm : ∀ x y → (x ≡ᵇ y) ≡ (y ≡ᵇ x)
  beq-comm zero    zero    = rfl
  beq-comm zero    (suc y) = rfl
  beq-comm (suc x) zero    = rfl
  beq-comm (suc x) (suc y) = beq-comm x y

  beq⇒≡ : ∀ {x y} → (x ≡ᵇ y) ≡ true → x ≡ y
  beq⇒≡ {x} {y} e = ≡ᵇ⇒≡ x y (subst T (≡sym e) tt)

  ≡ᵇ-refl : ∀ z → (z ≡ᵇ z) ≡ true
  ≡ᵇ-refl zero    = rfl
  ≡ᵇ-refl (suc z) = ≡ᵇ-refl z

  ∧-swap : ∀ a b c → (a ∧ (b ∧ c)) ≡ (b ∧ (a ∧ c))
  ∧-swap true  true  c = rfl
  ∧-swap true  false c = rfl
  ∧-swap false true  c = rfl
  ∧-swap false false c = rfl

  eqAll-++ : ∀ x xs ys → eqAll x (xs ++ ys) ≡ (eqAll x xs ∧ eqAll x ys)
  eqAll-++ x []       ys = rfl
  eqAll-++ x (z ∷ xs) ys = ≡trans (cong ((x ≡ᵇ z) ∧_) (eqAll-++ x xs ys)) (≡sym (∧-assoc (x ≡ᵇ z) (eqAll x xs) (eqAll x ys)))

  -- Exchanging the first two entries.
  head-swap : ∀ x y w → allEq (x ∷ y ∷ w) ≡ allEq (y ∷ x ∷ w)
  head-swap x y w = ≡trans (allEq-eqAll x (y ∷ w)) (≡trans (go (x ≡ᵇ y) rfl) (≡sym (allEq-eqAll y (x ∷ w))))
    where
    go : ∀ c → (x ≡ᵇ y) ≡ c → (c ∧ eqAll x w) ≡ ((y ≡ᵇ x) ∧ eqAll y w)
    go true  e with beq⇒≡ {x} {y} e
    ... | rfl = ≡sym (cong (_∧ eqAll x w) (≡ᵇ-refl x))
    go false e = ≡sym (cong (_∧ eqAll y w) (≡trans (≡sym (beq-comm x y)) e))

allEq-swap : ∀ pre x y w → allEq (pre ++ (x ∷ y ∷ w)) ≡ allEq (pre ++ (y ∷ x ∷ w))
allEq-swap []        x y w = head-swap x y w
allEq-swap (p ∷ pre) x y w =
  ≡trans (allEq-eqAll p (pre ++ (x ∷ y ∷ w)))
  (≡trans (eqAll-++ p pre (x ∷ y ∷ w))
  (≡trans (cong (eqAll p pre ∧_) (∧-swap (p ≡ᵇ x) (p ≡ᵇ y) (eqAll p w)))
  (≡trans (≡sym (eqAll-++ p pre (y ∷ x ∷ w)))
          (≡sym (allEq-eqAll p (pre ++ (y ∷ x ∷ w)))))))

------------------------------------------------------------------------
-- The EPR tensor

-- Marked coordinates of an exchanged index, behind an arbitrary prefix.
marks-swap : ∀ {p fs gs} (s : Swap p fs gs) (P : Mask fs) (m : ℕ) (pre : List ℕ)
  (y : Index (Pshape gs (swapMask s P) m)) →
  allEq (pre ++ marks {fs} {m} P (backIx (swapS s P m) y)) ≡ allEq (pre ++ marks {gs} {m} (swapMask s P) y)
marks-swap here (true  , true  , P) m pre (a , b , y) = allEq-swap pre (toℕ b) (toℕ a) (marks P y)
marks-swap here (true  , false , P) m pre (a , b , y) = rfl
marks-swap here (false , true  , P) m pre (a , b , y) = rfl
marks-swap here (false , false , P) m pre (a , b , y) = rfl
marks-swap (there s) (true  , P) m pre (i , y) =
  ≡trans (cong allEq (≡sym (++-assoc pre (toℕ i ∷ []) _)))
  (≡trans (marks-swap s P m (pre ++ (toℕ i ∷ [])) y)
          (cong allEq (++-assoc pre (toℕ i ∷ []) _)))
marks-swap (there s) (false , P) m pre (i , y) = marks-swap s P m pre y

eprM-swap : ∀ {p fs gs} (s : Swap p fs gs) (P : Mask fs) (m : ℕ) →
  swapT (swapS s P m) (EprM P m) ≈ᵗ EprM (swapMask s P) m
eprM-swap s P m y = reflexive (cong (λ v → if v then 1# else 0#) (marks-swap s P m [] y))

restricts-swapE : ∀ {p fs gs} (s : Swap p fs gs) (P : Mask fs) (m : ℕ) {T : Tensor fs} →
  Restricts T (EprM P m) → Restricts (swapT s T) (EprM (swapMask s P) m)
restricts-swapE s P m r = restricts-congʳ (eprM-swap s P m) (restricts-swap (swapS s P m) s r)

restricts-unswapE : ∀ {p fs gs} (s : Swap p fs gs) (P : Mask fs) (m : ℕ) {T : Tensor fs} →
  Restricts (swapT s T) (EprM (swapMask s P) m) → Restricts T (EprM P m)
restricts-unswapE s P m r =
  restricts-unswap (swapS s P m) s (restricts-congʳ (λ y → sym (eprM-swap s P m y)) r)
