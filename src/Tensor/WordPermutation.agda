{-# OPTIONS --safe --without-K #-}
-- Invariance of the word sum under permutations of positions.
--
-- `box F = Σ_{w ∈ {1..a}^d} F(w)` (Matrix.Determinant.box) is a nested sum over `d` letters.
-- Reading a word as a number in base a (`Tensor.WordBasis.wix`/`wenum`) turns it into a sum over
-- `Fin (a ^ d)` (`box-enum`, by `Matrix.Kronecker.sum-combine`). A permutation π of the d positions acts on
-- words by `act`; conjugating by `wix`/`wenum` gives a permutation of `Fin (a ^ d)`, and the standard
-- library lemma `sum-permute` yields
--   * `box-act`:   Σ_w F(π·w) = Σ_w F(w),
--   * `inner-act`: ⟨x∘(π·), y∘(π·)⟩ = ⟨x, y⟩, i.e. the action on coefficient functions is an isometry.
-- This closes the gap noted in `Tensor.WordBasis` (isometry on the Gram level only).
module Tensor.WordPermutation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Fin.Base using (Fin; combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate∘lookup)
open import Data.Vec.Functional using (rearrange)
open import Function.Bundles using (mk↔ₛ′)
open import Data.Integer.Base as ZB using (ℤ)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; sum-permute)
import Matrix.Kronecker Z.+-*-commutativeSemiring as K
open import Tensor.WordBasis using (Word; wix; wenum; wenum-wix; wix-wenum; inner; Perm; act)

wenum-combine : ∀ {a} d (i : Fin a) (j : Fin (a ^ d)) → wenum (suc d) (combine i j) ≡ i ∷ wenum d j
wenum-combine {a} d i j = go (remQuot-combine {a} {a ^ d} i j)
  where
  go : ∀ {p} → p ≡ (i , j) → proj₁ p ∷ wenum d (proj₂ p) ≡ i ∷ wenum d j
  go refl = refl

-- Σ_w F(w) = Σ_{k < a^d} F(wenum k)
box-enum : ∀ {a} d (F : Word a d → ℤ) → box {m = a} {d = d} F ≡ sum {a ^ d} (λ k → F (wenum d k))
box-enum zero F = sym (Z.+-identityʳ (F []))
box-enum {a} (suc d) F =
  trans (sum-cong-≋ {a} (λ x → box-enum d (λ v → F (x ∷ v))))
  (trans (sum-cong-≋ {a} (λ i → sum-cong-≋ {a ^ d} (λ j → cong F (sym (wenum-combine d i j)))))
         (sym (K.sum-combine a {a ^ d} (λ k → F (wenum (suc d) k)))))

-- The inverse permutation of positions undoes `act`.
inv : ∀ {d} → Perm d → Perm d
inv p = record { π = π⁻¹ ; π⁻¹ = π ; π⁻¹π = ππ⁻¹ ; ππ⁻¹ = π⁻¹π } where open Perm p

act-inv : ∀ {a d} (p : Perm d) (w : Word a d) → act (inv p) (act p w) ≡ w
act-inv {a} {d} p w = trans (tabulate-cong pt) (tabulate∘lookup w)
  where
  open Perm p
  pt : ∀ i → lookup (act p w) (π⁻¹ i) ≡ lookup w i
  pt i = trans (lookup∘tabulate (λ j → lookup w (π j)) (π⁻¹ i)) (cong (lookup w) (ππ⁻¹ i))

-- act p as a permutation of Fin (a ^ d)
act-perm : ∀ {a d} → Perm d → Permutation (a ^ d) (a ^ d)
act-perm {a} {d} p = mk↔ₛ′ (λ k → wix (act p (wenum d k))) (λ k → wix (act (inv p) (wenum d k)))
  (λ k → trans (cong (λ w → wix (act p w)) (wenum-wix (act (inv p) (wenum d k))))
          (trans (cong wix (act-inv (inv p) (wenum d k))) (wix-wenum d k)))
  (λ k → trans (cong (λ w → wix (act (inv p) w)) (wenum-wix (act p (wenum d k))))
          (trans (cong wix (act-inv p (wenum d k))) (wix-wenum d k)))

-- Σ_w F(π·w) = Σ_w F(w)
box-act : ∀ {a d} (p : Perm d) (F : Word a d → ℤ) → box {m = a} {d = d} (λ w → F (act p w)) ≡ box {m = a} {d = d} F
box-act {a} {d} p F =
  trans (box-enum d (λ w → F (act p w)))
  (trans (sum-cong-≋ {a ^ d} (λ k → cong F (sym (wenum-wix (act p (wenum d k))))))
  (trans (sym (sum-permute {a ^ d} (λ k → F (wenum d k)) (act-perm p)))
         (sym (box-enum d F))))

-- The action on coefficient functions is an isometry.
inner-act : ∀ {a d} (p : Perm d) (x y : Word a d → ℤ) → inner (λ w → x (act p w)) (λ w → y (act p w)) ≡ inner x y
inner-act p x y = box-act p (λ w → x w ZB.* y w)
