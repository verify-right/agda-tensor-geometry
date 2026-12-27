{-# OPTIONS --safe --without-K #-}
-- Positions and pair masks under the exchange of two adjacent legs.
--
-- For `s : Swap p fs gs` (`Tensor.LegSwap`) the transposition of positions is
--   swapPos s : Fin |fs| → Fin |gs|     p ↔ p + 1, every other position fixed,
-- defined by recursion on s.  The mask exchange `swapMask` (`Tensor.LegSwapMask`) sends the single leg i to the single leg
-- `swapPos s i` (`swap-unit`) and commutes with unions of masks, so
--   `swap-pairF`  swapMask s (pairF fs i j) ≡ pairF gs (swapPos s i) (swapPos s j).
-- Membership is preserved (`maskAt-swap`) and products over positions are invariant (`∏-swapPos`).
-- Same method as `Tensor.LegRotationPairs`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegSwapPairs {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Base as ℕ
open import Data.Nat.Properties using (*-comm; *-assoc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegSwap R using (Swap; here; there)
open import Tensor.LegSwapMask R using (swapMask)
open import Tensor.LegRotationPairs R using (orMask; pairF-or)
open import Tensor.EPRPairF R using (pairF)
open import Arithmetic.FinProductPower using (∏)

swapPos : ∀ {p fs gs} → Swap p fs gs → Fin (length fs) → Fin (length gs)
swapPos here      zero          = suc zero
swapPos here      (suc zero)    = zero
swapPos here      (suc (suc i)) = suc (suc i)
swapPos (there s) zero          = zero
swapPos (there s) (suc i)       = suc (swapPos s i)

maskAt-swap : ∀ {p fs gs} (s : Swap p fs gs) (N : Mask fs) (i : Fin (length fs)) →
  maskAt gs (swapMask s N) (swapPos s i) ≡ maskAt fs N i
maskAt-swap here      (x , y , N) zero          = refl
maskAt-swap here      (x , y , N) (suc zero)    = refl
maskAt-swap here      (x , y , N) (suc (suc i)) = refl
maskAt-swap (there s) (x , N)     zero          = refl
maskAt-swap (there s) (x , N)     (suc i)       = maskAt-swap s N i

swap-no : ∀ {p fs gs} (s : Swap p fs gs) → swapMask s (noMask fs) ≡ noMask gs
swap-no here      = refl
swap-no (there s) = cong (false ,_) (swap-no s)

swap-or : ∀ {p fs gs} (s : Swap p fs gs) (P Q : Mask fs) →
  swapMask s (orMask fs P Q) ≡ orMask gs (swapMask s P) (swapMask s Q)
swap-or here      (a , b , P) (c , d , Q) = refl
swap-or (there s) (a , P)     (c , Q)     = cong (_ ,_) (swap-or s P Q)

swap-unit : ∀ {p fs gs} (s : Swap p fs gs) (i : Fin (length fs)) → swapMask s (unitMask fs i) ≡ unitMask gs (swapPos s i)
swap-unit here      zero          = refl
swap-unit here      (suc zero)    = refl
swap-unit here      (suc (suc i)) = refl
swap-unit (there s) zero          = cong (true ,_) (swap-no s)
swap-unit (there s) (suc i)       = cong (false ,_) (swap-unit s i)

swap-pairF : ∀ {p fs gs} (s : Swap p fs gs) (i j : Fin (length fs)) →
  swapMask s (pairF fs i j) ≡ pairF gs (swapPos s i) (swapPos s j)
swap-pairF {fs = fs} {gs} s i j =
  trans (cong (swapMask s) (pairF-or fs i j))
  (trans (swap-or s (unitMask fs i) (unitMask fs j))
  (trans (cong₂ (orMask gs) (swap-unit s i) (swap-unit s j))
         (sym (pairF-or gs (swapPos s i) (swapPos s j)))))

∏-swapPos : ∀ {p fs gs} (s : Swap p fs gs) (h : Fin (length gs) → ℕ) → ∏ (h ∘ swapPos s) ≡ ∏ h
∏-swapPos {fs = a ∷ b ∷ fs} here h = swap3 (h (suc zero)) (h zero) (∏ (λ i → h (suc (suc i))))
  where
  swap3 : ∀ x y z → x * (y * z) ≡ y * (x * z)
  swap3 x y z = trans (sym (*-assoc x y z)) (trans (cong (_* z) (*-comm x y)) (*-assoc y x z))
∏-swapPos (there s) h = cong (h zero *_) (∏-swapPos s (h ∘ suc))
