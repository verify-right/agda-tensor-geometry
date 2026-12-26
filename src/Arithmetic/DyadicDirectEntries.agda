{-# OPTIONS --safe --without-K #-}
-- Entries of a direct sum are entries of a summand, or zero.
--
-- Let `direct (leg z) T U` be the direct sum of tensors of order ≥ 1 (`Tensor.Legwise.Ops.direct`).  Every index
-- of the sum lies in exactly one of three classes (`classify`):
--   all legs in the left block   (the entry is an entry of T),
--   all legs in the right block  (the entry is an entry of U),
--   some leg left and some leg right  (the entry is 0).
-- Hence a predicate Q that holds at 0 and at all entries of T and of U holds at all entries of the sum
-- (`direct-pres`).  This applies to `Small e`, which is not closed under addition, and to `Div2 e`.
-- The entries of a direct sum are the block structure of Christandl–Vrana–Zuiddam, "Universal points in the
-- asymptotic spectrum of tensors", J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851.
module Arithmetic.DyadicDirectEntries where

open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt⁻¹-↑ˡ; splitAt⁻¹-↑ʳ)
open import Data.List.Base using (_∷_)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct)
open import Arithmetic.DirectEntry CS
  using (inl; inr; HasLeft; HasRight; here; there; direct-inl; direct-inr; direct-mixed)

private variable
  ds es fs : Shape

-- Left-leading dichotomy: the rest of an index is all-left or has a right leg.
dichL : (z : Zip _+ₙ_ ds es fs) (x : Index fs) → (Σ (Index ds) λ i → x ≡ inl z i) ⊎ HasRight z x
dichL end tt = inj₁ (tt , refl)
dichL (leg {d} {e} z) (x , xs) with splitAt d x in eq
... | inj₂ k = inj₂ (here eq)
... | inj₁ k with dichL z xs
...   | inj₁ (i , r) = inj₁ ((k , i) , ≡.cong₂ _,_ (sym (splitAt⁻¹-↑ˡ eq)) r)
...   | inj₂ h = inj₂ (there h)

dichR : (z : Zip _+ₙ_ ds es fs) (x : Index fs) → (Σ (Index es) λ j → x ≡ inr z j) ⊎ HasLeft z x
dichR end tt = inj₁ (tt , refl)
dichR (leg {d} {e} z) (x , xs) with splitAt d x in eq
... | inj₁ k = inj₂ (here eq)
... | inj₂ k with dichR z xs
...   | inj₁ (j , r) = inj₁ ((k , j) , ≡.cong₂ _,_ (sym (splitAt⁻¹-↑ʳ eq)) r)
...   | inj₂ h = inj₂ (there h)

-- Every index of a nonempty direct sum is all-left, all-right, or mixed.
data Class {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (x : Index ((d +ₙ e) ∷ fs)) : Set where
  allL  : ∀ i → x ≡ inl (leg {d = d} {e = e} z) i → Class z x
  allR  : ∀ j → x ≡ inr (leg {d = d} {e = e} z) j → Class z x
  mixed : HasLeft (leg {d = d} {e = e} z) x → HasRight (leg {d = d} {e = e} z) x → Class z x

classify : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (x : Index ((d +ₙ e) ∷ fs)) → Class {d} {e} z x
classify {d} {e} z (x , xs) with splitAt d x in eq
... | inj₁ k with dichL z xs
...   | inj₁ (i , r) = allL (k , i) (≡.cong₂ _,_ (sym (splitAt⁻¹-↑ˡ eq)) r)
...   | inj₂ h = mixed (here eq) (there h)
classify {d} {e} z (x , xs) | inj₂ k with dichR z xs
...   | inj₁ (j , r) = allR (k , j) (≡.cong₂ _,_ (sym (splitAt⁻¹-↑ʳ eq)) r)
...   | inj₂ h = mixed (there h) (here eq)

-- A predicate true at 0 and at all entries of both summands is true at all entries of the sum.
direct-pres : ∀ (Q : ℚ → Set) → Q 0ℚ → ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs)
  {T : Tensor (d ∷ ds)} {U : Tensor (e ∷ es)} → (∀ i → Q (T i)) → (∀ j → Q (U j)) →
  ∀ x → Q (direct (leg {d = d} {e = e} z) T U x)
direct-pres Q q0 {d} {e} z {T} {U} qT qU x with classify {d} {e} z x
... | allL i r = subst Q (sym (trans (cong (direct (leg z) T U) r) (direct-inl z T U i))) (qT i)
... | allR j r = subst Q (sym (trans (cong (direct (leg z) T U) r) (direct-inr z T U j))) (qU j)
... | mixed l r = subst Q (sym (direct-mixed (leg z) T U l r)) q0

-- A decomposition T = P + (G + L) of each summand gives the decomposition of the direct sum.
direct-split : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs)
  {T P G L : Tensor (d ∷ ds)} {U P′ G′ L′ : Tensor (e ∷ es)} →
  (∀ i → T i ≡ P i ℚ.+ (G i ℚ.+ L i)) → (∀ j → U j ≡ P′ j ℚ.+ (G′ j ℚ.+ L′ j)) →
  ∀ x → direct (leg {d = d} {e = e} z) T U x
      ≡ direct (leg z) P P′ x ℚ.+ (direct (leg z) G G′ x ℚ.+ direct (leg z) L L′ x)
direct-split {d} {e} {ds} {es} z {T} {P} {G} {L} {U} {P′} {G′} {L′} sT sU x with classify {d} {e} z x
... | allL i r = trans (cong (direct (leg z) T U) r) (trans (direct-inl z T U i)
    (trans (sT i) (sym (≡.cong₂ ℚ._+_ (go P P′ i r) (≡.cong₂ ℚ._+_ (go G G′ i r) (go L L′ i r))))))
  where
  go : ∀ (A : Tensor (d ∷ ds)) (B : Tensor (e ∷ es)) (i : Index (d ∷ ds)) → x ≡ inl (leg z) i → direct (leg z) A B x ≡ A i
  go A B i r = trans (cong (direct (leg z) A B) r) (direct-inl z A B i)
... | allR j r = trans (cong (direct (leg z) T U) r) (trans (direct-inr z T U j)
    (trans (sU j) (sym (≡.cong₂ ℚ._+_ (go P P′ j r) (≡.cong₂ ℚ._+_ (go G G′ j r) (go L L′ j r))))))
  where
  go : ∀ (A : Tensor (d ∷ ds)) (B : Tensor (e ∷ es)) (j : Index (e ∷ es)) → x ≡ inr (leg z) j → direct (leg z) A B x ≡ B j
  go A B j r = trans (cong (direct (leg z) A B) r) (direct-inr z A B j)
... | mixed l r = trans (direct-mixed (leg z) T U l r)
    (sym (trans (≡.cong₂ ℚ._+_ (direct-mixed (leg z) P P′ l r)
      (≡.cong₂ ℚ._+_ (direct-mixed (leg z) G G′ l r) (direct-mixed (leg z) L L′ l r))) refl))
