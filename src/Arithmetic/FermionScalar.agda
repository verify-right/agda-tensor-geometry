{-# OPTIONS --safe --without-K #-}
-- The scalar produced by contracting one differentiated mode pair.
--
-- Expand 1/(z - w) = Σ_r w^r z^(-r-1). The Hasse derivatives ∂_z^(i) and
-- ∂_w^(j) multiply the mode r term by
--
--   (-1)^i C(r + i, i) · C(r, j),
--
-- since C(-r-1, i) = (-1)^i C(r + i, i). Applied to the closed form they give
-- (-1)^i C(i + j, i) (z - w)^(-(i+j+1)). Setting z = 1 and w = X and comparing
-- the coefficient of X^(r-j) with the sequence F of (1 - X)^(-(i+j+1)) gives,
-- over ℤ and for all natural r, i, j (`differentiated-kernel`),
--
--   (-1)^i C(r + i, i) C(r, j) = (-1)^i C(i + j, i) F (i + j + 1) (r - j).
--
-- For r = j + t both sides count the same pairs of nested subsets:
-- C(r + i, i) C(r, j) = C(r + i, i + j) C(i + j, i)
-- (`Probability.SliceMoments.choose-incidence` at n = r + i, w = i + j, k = i),
-- and F (i + j + 1) t = C(t + i + j, i + j). For j > r, C(r, j) = 0 and r - j
-- is negative, where F vanishes. The kernel argument must be an integer: with
-- truncated subtraction r ∸ j = 0 the right side would be (-1)^i C(i + j, i)
-- instead of 0 (see `Arithmetic.FermionScalarExample`).
--
-- Source: constructive counterpart of `differentiated_kernel` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickKernel.lean
-- whose factors `negativeChoose r i` and `kernelNumerator i j` are written
-- out here as alt i * C(r + i, i) and alt i * C(i + j, i).
module Arithmetic.FermionScalar where

open import Data.Nat.Base as ℕ using (suc; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (+_; -[1+_]; -_; _-_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Probability.FixedWeight using (choose; choose-above)
open import Probability.FactorialInversion using (alt)
open import Probability.SliceMoments using (choose-incidence)
open import Arithmetic.FermionKernel using (F)

private
  -- C(j + t + i, i) C(j + t, j) = C(i + j, i) C(t + (i + j), i + j).
  incidence : ∀ t i j →
    choose (j ℕ.+ t ℕ.+ i) i ℕ.* choose (j ℕ.+ t) j
      ≡ choose (i ℕ.+ j) i ℕ.* choose (t ℕ.+ (i ℕ.+ j)) (i ℕ.+ j)
  incidence t i j = begin
    choose n i ℕ.* choose (j ℕ.+ t) j
      ≡⟨ cong₂ (λ a b → choose n i ℕ.* choose a b) (sym (ℕP.m+n∸n≡m (j ℕ.+ t) i)) (sym (ℕP.m+n∸m≡n i j)) ⟩
    choose n i ℕ.* choose (n ∸ i) (w ∸ i)
      ≡⟨ sym (choose-incidence n w i (ℕP.m≤m+n i j)) ⟩
    choose n w ℕ.* choose w i
      ≡⟨ ℕP.*-comm (choose n w) (choose w i) ⟩
    choose w i ℕ.* choose n w
      ≡⟨ cong (λ m → choose w i ℕ.* choose m w) (regroup j t i) ⟩
    choose w i ℕ.* choose (t ℕ.+ w) w ∎
    where
    open ≡-Reasoning
    n = j ℕ.+ t ℕ.+ i
    w = i ℕ.+ j
    regroup : ∀ j t i → j ℕ.+ t ℕ.+ i ≡ t ℕ.+ (i ℕ.+ j)
    regroup = solve-∀

  -- A natural-number product identity, cast to ℤ under a common sign.
  signed : ∀ i {a b c d} → a ℕ.* b ≡ c ℕ.* d → alt i * + a * + b ≡ alt i * + c * + d
  signed i {a} {b} {c} {d} e = trans (ℤP.*-assoc (alt i) (+ a) (+ b))
    (trans (cong (alt i *_) (trans (sym (ℤP.pos-* a b)) (trans (cong +_ e) (ℤP.pos-* c d))))
           (sym (ℤP.*-assoc (alt i) (+ c) (+ d))))

  -- Integer subtraction of naturals, above and below zero.
  above : ∀ j t → + (j ℕ.+ t) - + j ≡ + t
  above j t = trans (ℤP.m-n≡m⊖n (j ℕ.+ t) j)
    (trans (ℤP.⊖-≥ (ℕP.m≤m+n j t)) (cong +_ (ℕP.m+n∸m≡n j t)))

  below : ∀ r u → + r - + suc (r ℕ.+ u) ≡ -[1+ u ]
  below r u = trans (ℤP.m-n≡m⊖n r (suc (r ℕ.+ u)))
    (trans (ℤP.⊖-< (ℕ.s≤s (ℕP.m≤m+n r u)))
           (cong (λ m → - + m) (trans (cong (_∸ r) (sym (ℕP.+-suc r u))) (ℕP.m+n∸m≡n r (suc u)))))

  -- r = j + t.
  aligned : ∀ t i j →
    alt i * + choose (j ℕ.+ t ℕ.+ i) i * + choose (j ℕ.+ t) j
      ≡ alt i * + choose (i ℕ.+ j) i * F (suc (i ℕ.+ j)) (+ (j ℕ.+ t) - + j)
  aligned t i j = trans (signed i (incidence t i j))
    (cong (λ s → alt i * + choose (i ℕ.+ j) i * F (suc (i ℕ.+ j)) s) (sym (above j t)))

  -- j = r + u + 1: both sides vanish.
  vanishing : ∀ r u i →
    alt i * + choose (r ℕ.+ i) i * + choose r (suc (r ℕ.+ u))
      ≡ alt i * + choose (i ℕ.+ suc (r ℕ.+ u)) i * F (suc (i ℕ.+ suc (r ℕ.+ u))) (+ r - + suc (r ℕ.+ u))
  vanishing r u i = begin
    alt i * + choose (r ℕ.+ i) i * + choose r (suc (r ℕ.+ u))
      ≡⟨ cong (λ c → alt i * + choose (r ℕ.+ i) i * + c) (choose-above r (suc (r ℕ.+ u)) (ℕ.s≤s (ℕP.m≤m+n r u))) ⟩
    alt i * + choose (r ℕ.+ i) i * + 0
      ≡⟨ ℤP.*-zeroʳ (alt i * + choose (r ℕ.+ i) i) ⟩
    + 0
      ≡⟨ sym (ℤP.*-zeroʳ (alt i * + choose k i)) ⟩
    alt i * + choose k i * F (suc k) -[1+ u ]
      ≡⟨ cong (λ s → alt i * + choose k i * F (suc k) s) (sym (below r u)) ⟩
    alt i * + choose k i * F (suc k) (+ r - + suc (r ℕ.+ u)) ∎
    where
    open ≡-Reasoning
    k = i ℕ.+ suc (r ℕ.+ u)

-- The differentiated contraction scalar.
differentiated-kernel : ∀ r i j →
  alt i * + choose (r ℕ.+ i) i * + choose r j
    ≡ alt i * + choose (i ℕ.+ j) i * F (suc (i ℕ.+ j)) (+ r - + j)
differentiated-kernel r i j with j ℕP.≤? r
... | yes j≤r with ℕP.m≤n⇒∃[o]m+o≡n j≤r
...   | t , refl = aligned t i j
differentiated-kernel r i j | no j≰r with ℕP.m≤n⇒∃[o]m+o≡n (ℕP.≰⇒> j≰r)
...   | u , refl = vanishing r u i
