{-# OPTIONS --safe --without-K #-}
-- Entries of a tensor power of a direct sum, selected by a binary word.
--
-- The n-th tensor power of T ⊕ U has, on each leg, the n-fold product of the block coordinates.
-- Decode an index of the power into its n factor indices (`unpower`); the entry is the product
-- of the factor entries (`power-entry`).  Suppose every factor index carries one tag on all legs:
-- factor t is all-left when the word w has true at t and all-right when it has false.  Then the
-- entry equals T^{⊗k}(ls) · U^{⊗(n-k)}(rs) with k = ones w, where ls and rs are the left and right
-- factor indices in order (`shuffle-entry`), i.e. the factors are reordered so that the T-factors
-- come first.  The cases k = n and k = 0 are `all-left-entry` and `all-right-entry`.
-- Any other index has a mixed factor and its entry is 0 by `Arithmetic.DirectEntry.direct-mixed`.
-- This is the binomial expansion (T ⊕ U)^{⊗n} = ⊕_w T^{⊗ones w} ⊗ U^{⊗zeros w} used for the
-- asymptotic spectrum, Christandl, Vrana, Zuiddam, "Universal points in the asymptotic spectrum
-- of tensors", J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851.
open import Algebra.Bundles using (CommutativeSemiring)

module Arithmetic.WordShuffleProduct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_+_ to _+ₙ_)
open import Data.List.Base using (_∷_; map)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_) renaming (map to vmap)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Tensor.Legwise using (Zip; leg; power-step; unpair)
open import Tensor.Finite R using (Tensor; Index)
open Tensor.Legwise.Ops R using (direct; power)
open import Arithmetic.WordCoordinates using (ones; zeros; merge)
open import Arithmetic.DirectEntry R using (inl; inr; direct-inl; direct-inr)
import Arithmetic.FermionBasis as FB

-- The tag count of a word is the fermionic degree of the same Boolean vector.
ones≡degree : ∀ {n} (w : Vec _ n) → ones w ≡ FB.degree w
ones≡degree []          = P.refl
ones≡degree (true  ∷ w) = P.cong suc (ones≡degree w)
ones≡degree (false ∷ w) = ones≡degree w

-- Product of the entries of T at a list of factor indices.
prodE : ∀ {ds n} → Tensor ds → Vec (Index ds) n → Carrier
prodE T []       = 1#
prodE T (x ∷ xs) = T x * prodE T xs

-- Factor indices of an index of the n-th power, outermost factor first.
unpower : ∀ {ds} n → Index (map (_^ n) ds) → Vec (Index ds) n
unpower zero    _ = []
unpower {ds} (suc n) i = proj₁ (unpair (power-step ds n) i) ∷ unpower n (proj₂ (unpair (power-step ds n) i))

power-entry : ∀ {ds} (T : Tensor ds) n i → power T n i ≈ prodE T (unpower n i)
power-entry T zero    i = refl
power-entry {ds} T (suc n) i = *-cong refl (power-entry T n (proj₂ (unpair (power-step ds n) i)))

module _ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor (d ∷ ds)) (U : Tensor (e ∷ es)) where
  private
    Z = leg {d = d} {e = e} z
    swap-front : ∀ x y w → x * (y * w) ≈ y * (x * w)
    swap-front x y w = trans (sym (*-assoc x y w)) (trans (*-cong (*-comm x y) refl) (*-assoc y x w))

  -- Reordering the factors of a word-tagged product.
  shuffle-prod : ∀ {n} (w : Vec _ n) (ls : Vec (Index (d ∷ ds)) (ones w)) (rs : Vec (Index (e ∷ es)) (zeros w)) →
    prodE (direct Z T U) (merge w (vmap (inl Z) ls) (vmap (inr Z) rs)) ≈ prodE T ls * prodE U rs
  shuffle-prod []          []       []       = sym (*-identityˡ 1#)
  shuffle-prod (true  ∷ w) (l ∷ ls) rs       =
    trans (*-cong (direct-inl z T U l) (shuffle-prod w ls rs)) (sym (*-assoc _ _ _))
  shuffle-prod (false ∷ w) ls       (r ∷ rs) =
    trans (*-cong (direct-inr z T U r) (shuffle-prod w ls rs)) (swap-front _ _ _)

  shuffle-entry : ∀ {n} (w : Vec _ n) ls rs (i : Index (map (_^ n) (d +ₙ e ∷ fs))) →
    unpower n i ≡ merge w (vmap (inl Z) ls) (vmap (inr Z) rs) →
    power (direct Z T U) n i ≈ prodE T ls * prodE U rs
  shuffle-entry {n} w ls rs i eq =
    trans (power-entry (direct Z T U) n i) (trans (reflexive (P.cong (prodE (direct Z T U)) eq)) (shuffle-prod w ls rs))

  -- k = n: every factor is in the left block.
  all-left-prod : ∀ {n} (ls : Vec (Index (d ∷ ds)) n) → prodE (direct Z T U) (vmap (inl Z) ls) ≈ prodE T ls
  all-left-prod []       = refl
  all-left-prod (l ∷ ls) = *-cong (direct-inl z T U l) (all-left-prod ls)

  all-left-entry : ∀ {n} (ls : Vec (Index (d ∷ ds)) n) i → unpower n i ≡ vmap (inl Z) ls →
    power (direct Z T U) n i ≈ prodE T ls
  all-left-entry {n} ls i eq =
    trans (power-entry (direct Z T U) n i) (trans (reflexive (P.cong (prodE (direct Z T U)) eq)) (all-left-prod ls))

  -- k = 0: every factor is in the right block.
  all-right-prod : ∀ {n} (rs : Vec (Index (e ∷ es)) n) → prodE (direct Z T U) (vmap (inr Z) rs) ≈ prodE U rs
  all-right-prod []       = refl
  all-right-prod (r ∷ rs) = *-cong (direct-inr z T U r) (all-right-prod rs)

  all-right-entry : ∀ {n} (rs : Vec (Index (e ∷ es)) n) i → unpower n i ≡ vmap (inr Z) rs →
    power (direct Z T U) n i ≈ prodE U rs
  all-right-entry {n} rs i eq =
    trans (power-entry (direct Z T U) n i) (trans (reflexive (P.cong (prodE (direct Z T U)) eq)) (all-right-prod rs))
