{-# OPTIONS --safe --without-K #-}
-- Folding a direct sum of two equal shapes.
--
-- On a leg of dimension d the fold matrix is [I I], of shape d × (d + d).
-- Its two blocks are the identity, so it sends the left copy and the right
-- copy each to the original tensor. The direct sum is the sum of those
-- copies, and the action is linear, so the fold restricts the direct sum
-- to the entrywise sum. A leg of dimension zero has an empty index and
-- contributes the empty identity. No entry of either tensor is tested.
--
-- The empty shape is the scalar sum. A shape with one or more legs is the
-- inductive step.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.DirectSumFold {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Sum.Base as S
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open import Matrix.Base semiring using (·-identityˡ)
open import Matrix.Kronecker R using (sum-↑)
open Ops R using (direct; left; right)

private
  headᴹ : ∀ {e d es ds} → Maps (e ∷ es) (d ∷ ds) → Matrix e d
  headᴹ (A ∷ _) = A

  -- [I I] on one leg. The entry is the delta of either block.
  on-block : ∀ {d} → Fin d → Fin d S.⊎ Fin d → Carrier
  on-block i (S.inj₁ k) = I i k
  on-block i (S.inj₂ k) = I i k

foldMatrix : ∀ d → Matrix d (d ℕ.+ d)
foldMatrix d i j = on-block i (splitAt d j)

foldMaps : ∀ {ds fs} → Zip ℕ._+_ ds ds fs → Maps ds fs
foldMaps end     = []
foldMaps (leg {d} z) = foldMatrix d ∷ foldMaps z

private
  fold-↑ˡ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) (i k : Fin d) →
    foldMatrix d i (k ↑ˡ d) ≈ I i k
  fold-↑ˡ z d i k rewrite splitAt-↑ˡ d k d = refl

  fold-↑ʳ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) (i k : Fin d) →
    foldMatrix d i (d ↑ʳ k) ≈ I i k
  fold-↑ʳ z d i k rewrite splitAt-↑ʳ d d k = refl

  left-↑ˡ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) (k j : Fin d) →
    headᴹ (left (leg {d = d} {e = d} z)) (k ↑ˡ d) j ≈ I k j
  left-↑ˡ z d k j rewrite splitAt-↑ˡ d k d = refl

  left-↑ʳ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) (k j : Fin d) →
    headᴹ (left (leg {d = d} {e = d} z)) (d ↑ʳ k) j ≈ 0#
  left-↑ʳ z d k j rewrite splitAt-↑ʳ d d k = refl

  right-↑ˡ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) (k j : Fin d) →
    headᴹ (right (leg {d = d} {e = d} z)) (k ↑ˡ d) j ≈ 0#
  right-↑ˡ z d k j rewrite splitAt-↑ˡ d k d = refl

  right-↑ʳ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) (k j : Fin d) →
    headᴹ (right (leg {d = d} {e = d} z)) (d ↑ʳ k) j ≈ I k j
  right-↑ʳ z d k j rewrite splitAt-↑ʳ d d k = refl

  -- [I I] · [I ; 0] = I and [I I] · [0 ; I] = I.
  fold-left : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) →
    (foldMatrix d · headᴹ (left (leg {d = d} {e = d} z))) ≋ I
  fold-left z zero () ()
  fold-left z (suc n) i j = begin
    sum {suc n ℕ.+ suc n} (λ l → foldMatrix (suc n) i l * L l j)
      ≈⟨ sum-↑ (suc n) {suc n} (λ l → foldMatrix (suc n) i l * L l j) ⟩
    blockˡ + blockʳ
      ≈⟨ +-cong blockˡ-id blockʳ-zero ⟩
    I i j + 0#
      ≈⟨ +-identityʳ (I i j) ⟩
    I i j ∎
    where
    L = headᴹ (left (leg {d = suc n} {e = suc n} z))
    blockˡ = sum {suc n} (λ k → foldMatrix (suc n) i (k ↑ˡ suc n) * L (k ↑ˡ suc n) j)
    blockʳ = sum {suc n} (λ k → foldMatrix (suc n) i (suc n ↑ʳ k) * L (suc n ↑ʳ k) j)
    blockˡ-id = trans
      (sum-cong-≋ (λ k → *-cong (fold-↑ˡ z (suc n) i k) (left-↑ˡ z (suc n) k j)))
      (·-identityˡ I i j)
    blockʳ-zero = trans
      (sum-cong-≋ (λ k → trans (*-cong (fold-↑ʳ z (suc n) i k) (left-↑ʳ z (suc n) k j)) (zeroʳ (I i k))))
      (sum-zero (suc n))

  fold-right : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (d : ℕ) →
    (foldMatrix d · headᴹ (right (leg {d = d} {e = d} z))) ≋ I
  fold-right z zero () ()
  fold-right z (suc n) i j = begin
    sum {suc n ℕ.+ suc n} (λ l → foldMatrix (suc n) i l * Rt l j)
      ≈⟨ sum-↑ (suc n) {suc n} (λ l → foldMatrix (suc n) i l * Rt l j) ⟩
    blockˡ + blockʳ
      ≈⟨ +-cong blockˡ-zero blockʳ-id ⟩
    0# + I i j
      ≈⟨ +-identityˡ (I i j) ⟩
    I i j ∎
    where
    Rt = headᴹ (right (leg {d = suc n} {e = suc n} z))
    blockˡ = sum {suc n} (λ k → foldMatrix (suc n) i (k ↑ˡ suc n) * Rt (k ↑ˡ suc n) j)
    blockʳ = sum {suc n} (λ k → foldMatrix (suc n) i (suc n ↑ʳ k) * Rt (suc n ↑ʳ k) j)
    blockˡ-zero = trans
      (sum-cong-≋ (λ k → trans (*-cong (fold-↑ˡ z (suc n) i k) (right-↑ˡ z (suc n) k j)) (zeroʳ (I i k))))
      (sum-zero (suc n))
    blockʳ-id = trans
      (sum-cong-≋ (λ k → *-cong (fold-↑ʳ z (suc n) i k) (right-↑ʳ z (suc n) k j)))
      (·-identityˡ I i j)

  fold∘left : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) → (foldMaps z ⊙ left z) ≋ᵐ idMaps ds
  fold∘left end = []
  fold∘left (leg {d} z) = fold-left z d ∷ fold∘left z

  fold∘right : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) → (foldMaps z ⊙ right z) ≋ᵐ idMaps ds
  fold∘right end = []
  fold∘right (leg {d} z) = fold-right z d ∷ fold∘right z

  act-add : ∀ {es ds} (As : Maps es ds) (P Q : Tensor ds) →
    act As (λ i → P i + Q i) ≈ᵗ λ j → act As P j + act As Q j
  act-add [] P Q tt = refl
  act-add (_∷_ {d = d} A As) P Q (j , js) = begin
    sum {d} (λ i → A j i * act As (tail-at (λ x → P x + Q x) i) js)
      ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-add As (tail-at P i) (tail-at Q i) js)) ⟩
    sum {d} (λ i → A j i * (act As (tail-at P i) js + act As (tail-at Q i) js))
      ≈⟨ sum-cong-≋ {d} (λ i → distribˡ (A j i) _ _) ⟩
    sum {d} (λ i → A j i * act As (tail-at P i) js + A j i * act As (tail-at Q i) js)
      ≈⟨ ∑-distrib-+ (λ i → A j i * act As (tail-at P i) js) (λ i → A j i * act As (tail-at Q i) js) ⟩
    act (A ∷ As) P (j , js) + act (A ∷ As) Q (j , js) ∎

  recoverˡ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (S : Tensor ds) →
    act (foldMaps z) (act (left z) S) ≈ᵗ S
  recoverˡ {ds} z S i =
    trans (sym (act-comp (foldMaps z) (left z) S i))
    (trans (act-cong (fold∘left z) (λ _ → refl) i) (act-id ds S i))

  recoverʳ : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (T : Tensor ds) →
    act (foldMaps z) (act (right z) T) ≈ᵗ T
  recoverʳ {ds} z T i =
    trans (sym (act-comp (foldMaps z) (right z) T i))
    (trans (act-cong (fold∘right z) (λ _ → refl) i) (act-id ds T i))

-- The fold [I I] on every leg restricts the direct sum to the entrywise sum.
added : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (S T : Tensor ds) →
  act (foldMaps z) (direct z S T) ≈ᵗ λ x → S x + T x
added z S T i =
  trans (act-add (foldMaps z) (act (left z) S) (act (right z) T) i)
        (+-cong (recoverˡ z S i) (recoverʳ z T i))

fold-restricts : ∀ {ds fs} (z : Zip ℕ._+_ ds ds fs) (S T : Tensor ds) →
  Restricts (direct z S T) (λ x → S x + T x)
fold-restricts z S T = restricts (foldMaps z) (added z S T)
