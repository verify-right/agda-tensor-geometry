{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- A shared copy label picks one word of the prescribed degree.
-- Scatter that word on every leg, then sum over degrees.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.DegreeScatter {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; suc; _^_; _∸_) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (map; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor; Maps; []; _∷_; act; sum; sum-cong-≋)
open import Tensor.Restriction R using (Restricts; restricts-congʳ; restricts-refl)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops R using (direct; power)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.GroupedWordProjection R using (block; blockShape; module Counts)
open import Arithmetic.ScatterRestriction R using (scatterMaps)
open import Arithmetic.WordReassemblyGeneral R using (scatter; module Words)
open import Arithmetic.WordCoordinates using (ones; zeros)
open import Arithmetic.FermionBasis using (State; choose; decode)
open import Arithmetic.BinomialGrouping R using (binomial-grouping; indexed-copy-restricts)

private
  -- Only the leg count is used by indexed-copy-restricts.
  layout : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) n k l →
    Maps (map (_^ n) fs) (blockShape z k l)
  layout end n k l = []
  layout (leg z) n k l = (λ _ _ → 0#) ∷ layout z n k l

  inject : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) k l (w : State n) →
    ones w E.≡ k → zeros w E.≡ l → Maps (map (_^ n) fs) (blockShape z k l)
  inject z _ _ w E.refl E.refl = scatterMaps (scatter z w)

module Groups {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es)) where
  open Words z S T
  private
    Z = leg {d = d} {e} z
    U = direct Z S T
    entry : ∀ {n} k l (w : State n) p q x →
      act (inject Z k l w p q) (block Z S T k l) x ≈ piece x w
    entry _ _ w E.refl E.refl x = refl

  padded : ∀ n → Fin (suc n) → Tensor (map (_^ n) (d +ₙ e ∷ fs))
  padded n i x = sum {choose n (toℕ i)} (λ j → piece x (decode {n} {toℕ i} j))

  pad : ∀ n i → let k = toℕ i in
    Restricts (⟨ choose n k ⟩⊗ block Z S T k (n ∸ k)) (padded n i)
  pad n i = restricts-congʳ (λ x → sum-cong-≋ {choose n k} (λ j →
    entry k l (decode {n} {k} j) (ones-k j) (zeros-k j) x))
    (indexed-copy-restricts (layout Z n k l)
      (λ j → inject Z k l (decode {n} {k} j) (ones-k j) (zeros-k j)) (block Z S T k l))
    where
    k = toℕ i
    l = n ∸ k
    open Counts n k

  equality : ∀ n x → sum {suc n} (λ i → padded n i x) ≈ power U n x
  equality n x = trans (sym (binomial-grouping (piece {n} x))) (reassemble n x)

  assemble : ∀ n → Restricts (λ x → sum {suc n} (λ i → padded n i x)) (power U n)
  assemble n = restricts-congʳ (equality n) (restricts-refl _)
