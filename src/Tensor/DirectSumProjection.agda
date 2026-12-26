{-# OPTIONS --safe --without-K #-}
-- Each summand of a direct sum is a restriction of the direct sum.
--
-- Let S, T be tensors with at least one leg, and `direct z S T` their block-diagonal sum
-- (`Tensor.Legwise.Ops.direct`).  The transposes of the leg embeddings `left z` and `right z` are
-- the coordinate projections onto the first and the second block.  Results:
--   `tr-left`, `tr-right`   the projection families, `tr (left z)` and `tr (right z)`;
--   `proj-left`, `proj-right`
--                           act (tr (left z)) (S ⊕ T) ≈ S  and  act (tr (right z)) (S ⊕ T) ≈ T;
--   `restricts-⊕-left`, `restricts-⊕-right`
--                           Restricts (S ⊕ T) S  and  Restricts (S ⊕ T) T.
-- Proof.  On every leg, (left)ᵀ·left = (right)ᵀ·right = I and (left)ᵀ·right = (right)ᵀ·left = 0,
-- because the two blocks of the coordinates are disjoint.  Hence `act` of the projection
-- on S ⊕ T = act left S + act right T gives S + 0.  A zero matrix on one leg annihilates every
-- tensor (`Arithmetic.VanishingLeg.zero-head`), so at least one leg is required: on zero legs
-- the direct sum is the sum of two scalars.
-- This is the elementary fact S ≲ S ⊕ T of Strassen's restriction preorder, J. reine angew. Math.
-- 384 (1988), doi:10.1515/crll.1988.384.102, §1.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.DirectSumProjection (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (_,_)
open import Data.List.Base as List using (List)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (direct; left; right)
open import Tensor.Restriction R using (Restricts; restricts)
open import Arithmetic.VanishingLeg R using (zero-head)
open import Tensor.DirectSumRestriction R
  using (hd; left-ll; left-rl; right-ll; right-rl; act-+ᵗ; sum-null)
open import Tensor.FreeWireGroupingConcrete R using (I-sym)

open import Relation.Binary.Reasoning.Setoid setoid
open import Freyd.Cokernel semiring using (sum-split)
open import Matrix.Base semiring using (O)

------------------------------------------------------------------------
-- Transposed families

tr : ∀ {es ds} → Maps es ds → Maps ds es
tr []       = []
tr (A ∷ As) = (λ a j → A j a) ∷ tr As

------------------------------------------------------------------------
-- Inner products of block columns, on one leg

private
  -- Σ_j P(j,x) Q(j,y) over the two blocks, for the four pairs of embeddings.
  blocks : ∀ d e (P Q : Fin (d +ₙ e) → Carrier) {u v} →
    sum {d} (λ i → P (i ↑ˡ e) * Q (i ↑ˡ e)) ≈ u → sum {e} (λ j → P (d ↑ʳ j) * Q (d ↑ʳ j)) ≈ v →
    sum {d +ₙ e} (λ j → P j * Q j) ≈ u + v
  blocks d e P Q s1 s2 = trans (sum-split d e (λ j → P j * Q j)) (+-cong s1 s2)

  LL : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (a a′ : Fin d) →
    sum {d +ₙ e} (λ j → hd (left (leg {d = d} {e = e} z)) j a * hd (left (leg {d = d} {e = e} z)) j a′) ≈ I a a′
  LL {d} {e} z a a′ = trans (blocks d e _ _ S1 S2) (+-identityʳ _)
    where
    S1 : sum {d} (λ i → hd (left (leg {d = d} {e = e} z)) (i ↑ˡ e) a * hd (left (leg {d = d} {e = e} z)) (i ↑ˡ e) a′) ≈ I a a′
    S1 = trans (sum-cong-≋ {d} (λ i → *-cong (trans (left-ll {d} {e} z i a) (reflexive (I-sym i a))) (left-ll {d} {e} z i a′)))
               (delta-left a (λ i → I i a′))
    S2 : sum {e} (λ j → hd (left (leg {d = d} {e = e} z)) (d ↑ʳ j) a * hd (left (leg {d = d} {e = e} z)) (d ↑ʳ j) a′) ≈ 0#
    S2 = sum-null e _ (λ j → trans (*-cong (left-rl {d} {e} z j a) refl) (zeroˡ _))

  RR : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (b b′ : Fin e) →
    sum {d +ₙ e} (λ j → hd (right (leg {d = d} {e = e} z)) j b * hd (right (leg {d = d} {e = e} z)) j b′) ≈ I b b′
  RR {d} {e} z b b′ = trans (blocks d e _ _ S1 S2) (+-identityˡ _)
    where
    S1 : sum {d} (λ i → hd (right (leg {d = d} {e = e} z)) (i ↑ˡ e) b * hd (right (leg {d = d} {e = e} z)) (i ↑ˡ e) b′) ≈ 0#
    S1 = sum-null d _ (λ i → trans (*-cong (right-ll {d} {e} z i b) refl) (zeroˡ _))
    S2 : sum {e} (λ j → hd (right (leg {d = d} {e = e} z)) (d ↑ʳ j) b * hd (right (leg {d = d} {e = e} z)) (d ↑ʳ j) b′) ≈ I b b′
    S2 = trans (sum-cong-≋ {e} (λ j → *-cong (trans (right-rl {d} {e} z j b) (reflexive (I-sym j b))) (right-rl {d} {e} z j b′)))
               (delta-left b (λ j → I j b′))

  LR : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (a : Fin d) (b : Fin e) →
    sum {d +ₙ e} (λ j → hd (left (leg {d = d} {e = e} z)) j a * hd (right (leg {d = d} {e = e} z)) j b) ≈ 0#
  LR {d} {e} z a b = trans (blocks d e _ _ S1 S2) (+-identityʳ _)
    where
    S1 : sum {d} (λ i → hd (left (leg {d = d} {e = e} z)) (i ↑ˡ e) a * hd (right (leg {d = d} {e = e} z)) (i ↑ˡ e) b) ≈ 0#
    S1 = sum-null d _ (λ i → trans (*-cong refl (right-ll {d} {e} z i b)) (zeroʳ _))
    S2 : sum {e} (λ j → hd (left (leg {d = d} {e = e} z)) (d ↑ʳ j) a * hd (right (leg {d = d} {e = e} z)) (d ↑ʳ j) b) ≈ 0#
    S2 = sum-null e _ (λ j → trans (*-cong (left-rl {d} {e} z j a) refl) (zeroˡ _))

  RL : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (b : Fin e) (a : Fin d) →
    sum {d +ₙ e} (λ j → hd (right (leg {d = d} {e = e} z)) j b * hd (left (leg {d = d} {e = e} z)) j a) ≈ 0#
  RL {d} {e} z b a = trans (blocks d e _ _ S1 S2) (+-identityʳ _)
    where
    S1 : sum {d} (λ i → hd (right (leg {d = d} {e = e} z)) (i ↑ˡ e) b * hd (left (leg {d = d} {e = e} z)) (i ↑ˡ e) a) ≈ 0#
    S1 = sum-null d _ (λ i → trans (*-cong (right-ll {d} {e} z i b) refl) (zeroˡ _))
    S2 : sum {e} (λ j → hd (right (leg {d = d} {e = e} z)) (d ↑ʳ j) b * hd (left (leg {d = d} {e = e} z)) (d ↑ʳ j) a) ≈ 0#
    S2 = sum-null e _ (λ j → trans (*-cong refl (left-rl {d} {e} z j a)) (zeroʳ _))

------------------------------------------------------------------------
-- Projections compose with the embeddings to the identity, resp. to 0

tr-left-left : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → (tr (left z) ⊙ left z) ≋ᵐ idMaps ds
tr-left-left end       = []
tr-left-left (leg z)   = (λ a a′ → LL z a a′) ∷ tr-left-left z

tr-right-right : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → (tr (right z) ⊙ right z) ≋ᵐ idMaps es
tr-right-right end     = []
tr-right-right (leg {d = d} {e = e} z) = (λ b b′ → RR {d} {e} z b b′) ∷ tr-right-right z

-- On the first leg the product of the two projections with the other block vanishes.
tr-left-right : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (T : Tensor (e List.∷ es)) →
  ∀ x → act (tr (left (leg {d = d} {e = e} z)) ⊙ right (leg z)) T x ≈ 0#
tr-left-right {d} {e} z T x =
  trans (act-cong {As = tr (left (leg z)) ⊙ right (leg z)} {As′ = O {d} {e} ∷ (tr (left z) ⊙ right z)}
          ((λ a b → LR {d} {e} z a b) ∷ ≋ᵐ-refl) (λ _ → refl) x)
        (zero-head (tr (left z) ⊙ right z) T x)

tr-right-left : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d List.∷ ds)) →
  ∀ x → act (tr (right (leg {d = d} {e = e} z)) ⊙ left (leg z)) S x ≈ 0#
tr-right-left {d} {e} z S x =
  trans (act-cong {As = tr (right (leg z)) ⊙ left (leg z)} {As′ = O {e} {d} ∷ (tr (right z) ⊙ left z)}
          ((λ b a → RL {d} {e} z b a) ∷ ≋ᵐ-refl) (λ _ → refl) x)
        (zero-head (tr (right z) ⊙ left z) S x)

------------------------------------------------------------------------
-- The projections recover the summands

proj-left : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d List.∷ ds)) (T : Tensor (e List.∷ es)) →
  act (tr (left (leg z))) (direct (leg z) S T) ≈ᵗ S
proj-left {d} {e} z S T x = begin
  act P (direct z′ S T) x
    ≈⟨ act-+ᵗ P (act (left z′) S) (act (right z′) T) x ⟩
  act P (act (left z′) S) x + act P (act (right z′) T) x
    ≈⟨ +-cong (sym (act-comp P (left z′) S x)) (sym (act-comp P (right z′) T x)) ⟩
  act (P ⊙ left z′) S x + act (P ⊙ right z′) T x
    ≈⟨ +-cong (act-cong {As = P ⊙ left z′} (tr-left-left z′) (λ _ → refl) x) (tr-left-right z T x) ⟩
  act (idMaps _) S x + 0#
    ≈⟨ trans (+-identityʳ _) (act-id _ S x) ⟩
  S x ∎
  where
  z′ = leg {d = d} {e = e} z
  P = tr (left z′)

proj-right : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d List.∷ ds)) (T : Tensor (e List.∷ es)) →
  act (tr (right (leg z))) (direct (leg z) S T) ≈ᵗ T
proj-right {d} {e} z S T x = begin
  act P (direct z′ S T) x
    ≈⟨ act-+ᵗ P (act (left z′) S) (act (right z′) T) x ⟩
  act P (act (left z′) S) x + act P (act (right z′) T) x
    ≈⟨ +-cong (sym (act-comp P (left z′) S x)) (sym (act-comp P (right z′) T x)) ⟩
  act (P ⊙ left z′) S x + act (P ⊙ right z′) T x
    ≈⟨ +-cong (tr-right-left z S x) (act-cong {As = P ⊙ right z′} (tr-right-right z′) (λ _ → refl) x) ⟩
  0# + act (idMaps _) T x
    ≈⟨ trans (+-identityˡ _) (act-id _ T x) ⟩
  T x ∎
  where
  z′ = leg {d = d} {e = e} z
  P = tr (right z′)

restricts-⊕-left : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d List.∷ ds)) (T : Tensor (e List.∷ es)) →
  Restricts (direct (leg z) S T) S
restricts-⊕-left z S T = restricts (tr (left (leg z))) (proj-left z S T)

restricts-⊕-right : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d List.∷ ds)) (T : Tensor (e List.∷ es)) →
  Restricts (direct (leg z) S T) T
restricts-⊕-right z S T = restricts (tr (right (leg z))) (proj-right z S T)
