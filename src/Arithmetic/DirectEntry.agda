{-# OPTIONS --safe --without-K #-}
-- Entries of the direct sum of two tensors.
--
-- `Tensor.Legwise.Ops.direct z T U` places T and U in disjoint coordinate blocks on every leg:
-- leg s of the result has d_s + e_s coordinates, the first d_s for T and the last e_s for U.
-- It is defined as act (left z) T + act (right z) U, with the block injections as local maps.
--   `direct-inl`    on an all-left index the entry is T i (at least one leg);
--   `direct-inr`    on an all-right index the entry is U j (at least one leg);
--   `direct-mixed`  if one leg is in the left block and another in the right block, the entry is 0.
-- With no legs both sides are scalars and the direct sum is T tt + U tt, so the homogeneous
-- cases need a nonempty leg list.  This is the standard block structure of the direct sum of
-- tensors, see Christandl, Vrana, Zuiddam, "Universal points in the asymptotic spectrum of
-- tensors", J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851.
open import Algebra.Bundles using (CommutativeSemiring)

module Arithmetic.DirectEntry {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (_∷_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Tensor.Legwise using (Zip; end; leg)
open import Tensor.Finite R using (Tensor; Index; act; sum; sum-cong-≋; sum-zero; delta-left)
open import Tensor.Reindex R using (Legs; []; _∷_; at)
open Tensor.Legwise.Ops R using (left; right; direct)

-- Embedding of the left and right index blocks.
inlLegs : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Legs ds fs
inlLegs end             = []
inlLegs (leg {e = e} z) = (_↑ˡ e) ∷ inlLegs z

inrLegs : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Legs es fs
inrLegs end             = []
inrLegs (leg {d = d} z) = (d ↑ʳ_) ∷ inrLegs z

inl : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Index ds → Index fs
inl z = at (inlLegs z)

inr : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Index es → Index fs
inr z = at (inrLegs z)

-- Some leg of the index lies in the left (resp. right) block.
data HasLeft : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Index fs → Set where
  here  : ∀ {d e ds es fs} {z : Zip _+ₙ_ ds es fs} {x : Fin (d +ₙ e)} {xs} {k : Fin d} →
          splitAt d x ≡ inj₁ k → HasLeft (leg {d = d} {e = e} z) (x , xs)
  there : ∀ {d e ds es fs} {z : Zip _+ₙ_ ds es fs} {x : Fin (d +ₙ e)} {xs} →
          HasLeft z xs → HasLeft (leg {d = d} {e = e} z) (x , xs)

data HasRight : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Index fs → Set where
  here  : ∀ {d e ds es fs} {z : Zip _+ₙ_ ds es fs} {x : Fin (d +ₙ e)} {xs} {k : Fin e} →
          splitAt d x ≡ inj₂ k → HasRight (leg {d = d} {e = e} z) (x , xs)
  there : ∀ {d e ds es fs} {z : Zip _+ₙ_ ds es fs} {x : Fin (d +ₙ e)} {xs} →
          HasRight z xs → HasRight (leg {d = d} {e = e} z) (x , xs)

private
  sum-null : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum f ≈ 0#
  sum-null {n} f h = trans (sum-cong-≋ {n} h) (sum-zero n)

-- The left injection restricts to the identity on the left block ...
left-inl : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor ds) i → act (left z) T (inl z i) ≈ T i
left-inl end T tt = refl
left-inl (leg {d} {e} z) T (i , is) rewrite splitAt-↑ˡ d i e =
  trans (sum-cong-≋ {d} (λ k → *-cong refl (left-inl z (λ ks → T (k , ks)) is)))
        (delta-left i (λ k → T (k , is)))

-- ... and vanishes as soon as one leg is in the right block.
left-null : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor ds) {x} → HasRight z x → act (left z) T x ≈ 0#
left-null (leg {d} z) T {x , _} (here eq) rewrite eq = sum-null {d} _ (λ _ → zeroˡ _)
left-null (leg {d} z) T (there h) =
  sum-null {d} _ (λ k → trans (*-cong refl (left-null z (λ ks → T (k , ks)) h)) (zeroʳ _))

right-inr : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (U : Tensor es) j → act (right z) U (inr z j) ≈ U j
right-inr end U tt = refl
right-inr (leg {d} {e} z) U (j , js) rewrite splitAt-↑ʳ d e j =
  trans (sum-cong-≋ {e} (λ k → *-cong refl (right-inr z (λ ks → U (k , ks)) js)))
        (delta-left j (λ k → U (k , js)))

right-null : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (U : Tensor es) {x} → HasLeft z x → act (right z) U x ≈ 0#
right-null (leg {d} {e} z) U {x , _} (here eq) rewrite eq = sum-null {e} _ (λ _ → zeroˡ _)
right-null (leg {d} {e} z) U (there h) =
  sum-null {e} _ (λ k → trans (*-cong refl (right-null z (λ ks → U (k , ks)) h)) (zeroʳ _))

-- Every nonempty all-left index has a left leg; likewise on the right.
inl-left : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) i → HasLeft (leg {d = d} {e = e} z) (inl (leg {d = d} {e = e} z) i)
inl-left {d} {e} z (i , is) = here (splitAt-↑ˡ d i e)

inr-right : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) j → HasRight (leg {d = d} {e = e} z) (inr (leg {d = d} {e = e} z) j)
inr-right {d} {e} z (j , js) = here (splitAt-↑ʳ d e j)

direct-inl : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor (d ∷ ds)) (U : Tensor (e ∷ es)) i →
  direct (leg {d = d} {e = e} z) T U (inl (leg {d = d} {e = e} z) i) ≈ T i
direct-inl {d} {e} z T U i =
  trans (+-cong (left-inl (leg {d = d} {e = e} z) T i) (right-null (leg {d = d} {e = e} z) U (inl-left z i))) (+-identityʳ (T i))

direct-inr : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor (d ∷ ds)) (U : Tensor (e ∷ es)) j →
  direct (leg {d = d} {e = e} z) T U (inr (leg {d = d} {e = e} z) j) ≈ U j
direct-inr {d} {e} z T U j =
  trans (+-cong (left-null (leg {d = d} {e = e} z) T (inr-right z j)) (right-inr (leg {d = d} {e = e} z) U j)) (+-identityˡ (U j))

direct-mixed : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor ds) (U : Tensor es) {x} →
  HasLeft z x → HasRight z x → direct z T U x ≈ 0#
direct-mixed z T U l r = trans (+-cong (left-null z T r) (right-null z U l)) (+-identityʳ _)
