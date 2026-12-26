{-# OPTIONS --safe --without-K #-}
-- Extension of a permutation of Fin d to a map ℕ → ℕ, and the clamped restriction ℕ → ℕ to Fin d → Fin d.
--
-- Setting. `Arithmetic.PermGroupAlgebra` works with Perm = ℕ → ℕ; the word basis of
-- `Tensor.WordBasis` uses the records `Perm d` of mutually inverse maps of `Fin d`. This module connects them.
--   * `ext p`:    the extension of p : Perm d by the identity outside {0,…,d-1}.
--   * `ext-id`, `ext-∘`, `ext-cong`, `ext-inv`: ext is a monoid homomorphism (pointwise equalities),
--     with `_∘ₚ_`, `idₚ` the composition and identity of the records. Hence Perm d acts on any
--     Perm-set through ext, and ext p is a bijection of ℕ preserving {0,…,d-1} (`ext-<`, `ext-ge`).
--   * `cl g`:     the clamp Fin d → Fin d of an arbitrary g : ℕ → ℕ, i ↦ g(i) if g(i) < d and i otherwise.
--     It depends only on the values of g (`cl-cong`), is the identity-on-Fin-d inverse of ext
--     (`cl-ext : cl (ext p) = π p`) and is multiplicative on maps that preserve {0,…,d-1}
--     (`cl-∘`, `Dp`).
-- Source: elementary; the identity-extension of S_d ⊂ S_∞ (e.g. Sagan, The Symmetric Group, 2nd ed., §1.1).
module Arithmetic.FinPermExtension where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_)
open import Data.Nat.Properties using (_<?_; <-irrelevant; ≮⇒≥; <⇒≱)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; fromℕ<-toℕ; toℕ-fromℕ<; toℕ-injective)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality

import Tensor.WordBasis as W
open W using (Perm)
open import Tensor.WordPermutation using (inv)

private
  module P = W.Perm

------------------------------------------------------------------------
-- Identity and composition of the records

idₚ : ∀ {d} → Perm d
idₚ = record { π = λ i → i ; π⁻¹ = λ i → i ; π⁻¹π = λ _ → refl ; ππ⁻¹ = λ _ → refl }

infixr 9 _∘ₚ_
_∘ₚ_ : ∀ {d} → Perm d → Perm d → Perm d
p ∘ₚ q = record
  { π = λ i → P.π p (P.π q i)
  ; π⁻¹ = λ i → P.π⁻¹ q (P.π⁻¹ p i)
  ; π⁻¹π = λ i → trans (cong (P.π⁻¹ q) (P.π⁻¹π p (P.π q i))) (P.π⁻¹π q i)
  ; ππ⁻¹ = λ i → trans (cong (P.π p) (P.ππ⁻¹ q (P.π⁻¹ p i))) (P.ππ⁻¹ p i)
  }

------------------------------------------------------------------------
-- Extension by the identity

module _ {d : ℕ} where

  ext : Perm d → ℕ → ℕ
  ext p n with n <? d
  ... | yes q = toℕ (P.π p (fromℕ< q))
  ... | no _ = n

  ext-lt : ∀ p {n} (q : n < d) → ext p n ≡ toℕ (P.π p (fromℕ< q))
  ext-lt p {n} q with n <? d
  ... | yes q' = cong (λ z → toℕ (P.π p (fromℕ< z))) (<-irrelevant q' q)
  ... | no ¬q = ⊥-elim (¬q q)

  ext-ge : ∀ p {n} → d ≤ n → ext p n ≡ n
  ext-ge p {n} q with n <? d
  ... | yes q' = ⊥-elim (<⇒≱ q' q)
  ... | no _ = refl

  -- values on Fin d
  ext-fin : ∀ p (i : Fin d) → ext p (toℕ i) ≡ toℕ (P.π p i)
  ext-fin p i = trans (ext-lt p (toℕ<n i)) (cong (λ z → toℕ (P.π p z)) (fromℕ<-toℕ i _))

  ext-< : ∀ p {n} → n < d → ext p n < d
  ext-< p {n} q = subst (_< d) (sym (ext-lt p q)) (toℕ<n _)

  ext-cong : ∀ {p q} → (∀ i → P.π p i ≡ P.π q i) → ∀ n → ext p n ≡ ext q n
  ext-cong {p} {q} e n = go (n <? d)
    where
    go : Dec (n < d) → ext p n ≡ ext q n
    go (yes r) = trans (ext-lt p r) (trans (cong toℕ (e (fromℕ< r))) (sym (ext-lt q r)))
    go (no ¬r) = trans (ext-ge p (≮⇒≥ ¬r)) (sym (ext-ge q (≮⇒≥ ¬r)))

  ext-id : ∀ n → ext idₚ n ≡ n
  ext-id n = go (n <? d)
    where
    go : Dec (n < d) → ext idₚ n ≡ n
    go (yes r) = trans (ext-lt idₚ r) (toℕ-fromℕ< r)
    go (no ¬r) = ext-ge idₚ (≮⇒≥ ¬r)

  ext-∘ : ∀ p q n → ext (p ∘ₚ q) n ≡ ext p (ext q n)
  ext-∘ p q n = go (n <? d)
    where
    go : Dec (n < d) → ext (p ∘ₚ q) n ≡ ext p (ext q n)
    go (yes r) = trans (ext-lt (p ∘ₚ q) r)
      (sym (trans (cong (ext p) (ext-lt q r)) (ext-fin p (P.π q (fromℕ< r)))))
    go (no ¬r) = trans (ext-ge (p ∘ₚ q) (≮⇒≥ ¬r))
      (sym (trans (cong (ext p) (ext-ge q (≮⇒≥ ¬r))) (ext-ge p (≮⇒≥ ¬r))))

  -- ext p and ext (inv p) are mutually inverse bijections of ℕ
  ext-inv : ∀ p n → ext p (ext (inv p) n) ≡ n
  ext-inv p n = trans (sym (ext-∘ p (inv p) n)) (trans (ext-cong (P.ππ⁻¹ p) n) (ext-id n))

------------------------------------------------------------------------
-- Clamping an arbitrary map ℕ → ℕ to Fin d

  clAux : ℕ → Fin d → Fin d
  clAux n i with n <? d
  ... | yes q = fromℕ< q
  ... | no _ = i

  clAux-lt : ∀ {n} (q : n < d) i → clAux n i ≡ fromℕ< q
  clAux-lt {n} q i with n <? d
  ... | yes q' = refl
  ... | no ¬q = ⊥-elim (¬q q)

  cl : (ℕ → ℕ) → Fin d → Fin d
  cl g i = clAux (g (toℕ i)) i

  cl-cong : ∀ {g g'} → (∀ n → g n ≡ g' n) → ∀ i → cl g i ≡ cl g' i
  cl-cong e i = cong (λ z → clAux z i) (e (toℕ i))

  -- the clamp of an extension recovers the permutation
  cl-ext : ∀ p i → cl (ext p) i ≡ P.π p i
  cl-ext p i = trans (cong (λ z → clAux z i) (ext-fin p i))
    (trans (clAux-lt (toℕ<n (P.π p i)) i) (fromℕ<-toℕ _ _))

  -- g preserves {0,…,d-1}
  Dp : (ℕ → ℕ) → Set
  Dp g = ∀ n → n < d → g n < d

  cl-val : ∀ {g} → Dp g → ∀ i → toℕ (cl g i) ≡ g (toℕ i)
  cl-val dp i = trans (cong toℕ (clAux-lt (dp _ (toℕ<n i)) i)) (toℕ-fromℕ< _)

  -- on maps preserving {0,…,d-1}, clamping is multiplicative
  cl-∘ : ∀ {g h} → Dp g → Dp h → ∀ i → cl (λ n → g (h n)) i ≡ cl g (cl h i)
  cl-∘ {g} {h} dg dh i = trans (clAux-lt (dg _ (dh _ (toℕ<n i))) i)
    (sym (trans (cong (λ z → clAux (g z) (cl h i)) (cl-val dh i)) (clAux-lt (dg _ (dh _ (toℕ<n i))) (cl h i))))

  ext-Dp : ∀ p → Dp (ext p)
  ext-Dp p n q = ext-< p q
