{-# OPTIONS --safe --without-K #-}
-- The slice regrouping hypothesis of `Arithmetic.PreflatAdapters.local-cost`,
-- derived from three properties of an embedding emb of tensors into a
-- `TensorWorld` (the hypotheses of `Arithmetic.PreflatGrouping.Triangle`):
--   emb-restr  Restricts X U → emb U ≲ emb X
--   emb-kron   emb (kron z X Y) ≲ emb X ⊗ emb Y
--   emb-unit   emb (unit m ds) ≲ ⟨m⟩            (new; ⟨m⟩ = Σᵢ eᵢ^{⊗ds})
-- Result `emb-regroup`:
--   emb (slices ds (λ y → ⟨m⟩ ⊗ U y)) ≲ ⟨m⟩ ⊗ emb (slices ds U).
-- Proof: `Arithmetic.PartialCopy.partial-copy-restricts`, `emb-restr`,
-- `emb-kron` with X = unit m, `emb-unit` and `⊗-mono`.
-- No embedding is constructed here and no preflat is claimed to exist.
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.Preflat using (TensorWorld)

module Arithmetic.PreflatRegroup {c ℓ} (R : CommutativeSemiring c ℓ) (W : TensorWorld) (let open TensorWorld W) where

open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.List.Base using (_++_)
open import Tensor.Finite R using (Tensor; Index)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Legwise using (Zip)
open Tensor.Legwise.Ops R using (kron)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_; unit; copies)
open import Arithmetic.CrossingRoute R using (slices)
open import Arithmetic.PartialCopy R using (partial-copy-restricts)

module Regroup
  (emb : ∀ {ds} → Tensor ds → T)
  (emb-restr : ∀ {ds es} {X : Tensor ds} {U : Tensor es} → Restricts X U → emb U ≲ emb X)
  (emb-kron : ∀ {ds es fs} (z : Zip _·_ ds es fs) (X : Tensor ds) (Y : Tensor es) → emb (kron z X Y) ≲ (emb X ⊗ emb Y))
  (emb-unit : ∀ m ds → emb (unit m ds) ≲ ⟨ m ⟩)
  where

  emb-copy : ∀ {m ds} (X : Tensor ds) → emb (⟨ m ⟩⊗ X) ≲ (⟨ m ⟩ ⊗ emb X)
  emb-copy {m} {ds} X = ≲-trans (emb-kron (copies m ds) (unit m ds) X) (⊗-mono (emb-unit m ds) ≲-refl)

  emb-regroup : ∀ {m es} ds (U : Index ds → Tensor es) →
    emb (slices ds (λ y → ⟨ m ⟩⊗ U y)) ≲ (⟨ m ⟩ ⊗ emb (slices ds U))
  emb-regroup ds U = ≲-trans (emb-restr (partial-copy-restricts ds U)) (emb-copy (slices ds U))
