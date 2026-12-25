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
open import Data.List.Base using (_++_; map; length)
open import Data.List.Properties using (length-map)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Tensor.Finite R using (Tensor; Index)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Legwise using (Zip)
open Tensor.Legwise.Ops R using (kron)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_; unit; copies; labels)
open import Arithmetic.CrossingRoute R using (slices)
open import Arithmetic.PartialCopy R using (partial-copy-restricts)

module Regroup
  (n : ℕ)
  (emb : ∀ {ds} → length ds ≡ n → Tensor ds → T)
  (emb-restr : ∀ {ds es} (p : length ds ≡ n) (q : length es ≡ n) {X : Tensor ds} {U : Tensor es} →
    Restricts X U → emb q U ≲ emb p X)
  (emb-kron : ∀ {ds es fs} (p : length ds ≡ n) (q : length es ≡ n) (r : length fs ≡ n)
    (z : Zip _·_ ds es fs) (X : Tensor ds) (Y : Tensor es) → emb r (kron z X Y) ≲ (emb p X ⊗ emb q Y))
  (emb-unit : ∀ m ds (p : length ds ≡ n) (q : length (labels m ds) ≡ n) → emb q (unit m ds) ≲ ⟨ m ⟩)
  where

  emb-copy : ∀ {m ds} (p : length ds ≡ n) (q : length (map (m ·_) ds) ≡ n) (X : Tensor ds) →
    emb q (⟨ m ⟩⊗ X) ≲ (⟨ m ⟩ ⊗ emb p X)
  emb-copy {m} {ds} p q X = ≲-trans
    (emb-kron (E.trans (length-map _ ds) p) p q (copies m ds) (unit m ds) X)
    (⊗-mono (emb-unit m ds p (E.trans (length-map _ ds) p)) ≲-refl)

  emb-regroup : ∀ {m es} ds (U : Index ds → Tensor es)
    (p : length (ds ++ es) ≡ n) (q : length (ds ++ map (m ·_) es) ≡ n) →
    emb q (slices ds (λ y → ⟨ m ⟩⊗ U y)) ≲ (⟨ m ⟩ ⊗ emb p (slices ds U))
  emb-regroup {m} {es} ds U p q = ≲-trans
    (emb-restr q′ q (partial-copy-restricts ds U))
    (emb-copy p q′ (slices ds U))
    where
    q′ : length (map (m ·_) (ds ++ es)) ≡ n
    q′ = E.trans (length-map _ (ds ++ es)) p
