{-# OPTIONS --safe --without-K #-}
-- Extend a shape by k fresh singleton legs (dimension 1), in front,
-- and pull a tensor back along the resulting projection.
-- Eto, The Integers We Thought We Knew, §3 (site relabelling) and
-- Appendix A.1(a) (auxiliary points added before a submodularity push).
-- https://hexagonmath.org/pdf/2612.04265v1#page=8
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.UnitPrefix {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (replicate; _++_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (subst to ≡-subst; sym to ≡-sym)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)
open import Relation.Nullary.Negation using (¬_)
open import Tensor.Finite R public

-- k fresh dimension-1 legs, then the original shape unchanged.
-- Matches the Arithmetic.MaskPrefix convention of prepending k fresh
-- outside sites: here every fresh leg carries no information, since
-- Fin 1 has a single index.
unitPrefix : (k : ℕ) → Shape → Shape
unitPrefix k ds = replicate k 1 ++ ds

------------------------------------------------------------------------
-- Index-level maps

-- Insert k unit indices in front.
insert : (k : ℕ) {ds : Shape} → Index ds → Index (unitPrefix k ds)
insert zero    is = is
insert (suc k) is = zero , insert k is

-- Drop k unit indices from the front.
drop : (k : ℕ) {ds : Shape} → Index (unitPrefix k ds) → Index ds
drop zero    js       = js
drop (suc k) (_ , js) = drop k js

-- `drop` undoes `insert`: inserting unit indices and then dropping
-- them recovers the original index, by the computation rule of
-- `insert` immediately unwinding each `drop`.
drop-insert : ∀ k {ds} (is : Index ds) → drop k (insert k is) ≡ is
drop-insert zero    is = ≡-refl
drop-insert (suc k) is = drop-insert k is

-- `insert` undoes `drop`: every index of the extended shape is a unit
-- index followed by an index of the drop. The unit index component is
-- forced to be `zero`, the only element of `Fin 1` (there is no `suc`
-- case, since its argument would have type `Fin 0`), so this is the
-- η-rule for `Fin 1` transported along `_,_`.
insert-drop : ∀ k {ds} (js : Index (unitPrefix k ds)) → insert k (drop k js) ≡ js
insert-drop zero    js           = ≡-refl
insert-drop (suc k) (zero  , js) = cong (zero ,_) (insert-drop k js)
insert-drop (suc k) (suc () , js)

------------------------------------------------------------------------
-- Tensor-level extension

-- Extend a tensor by k fresh singleton legs, by pulling it back along
-- `drop`: the extended tensor reads off the unique entry of every
-- unit leg and otherwise reproduces the original tensor.
extend : (k : ℕ) {ds : Shape} → Tensor ds → Tensor (unitPrefix k ds)
extend k T js = T (drop k js)

-- `extend` evaluated at an inserted index is literally the original
-- entry, by `drop-insert`.
extend-insert : ∀ k {ds} (T : Tensor ds) (is : Index ds) →
  extend k T (insert k is) ≡ T is
extend-insert k T is = cong T (drop-insert k is)

------------------------------------------------------------------------
-- Preservation and reflection of nonzero entries

-- Extending a tensor preserves a nonzero entry: an entry of T that is
-- not ≈ 0# stays nonzero at the corresponding inserted index.
extend-preserves-nonzero : ∀ k {ds} (T : Tensor ds) (is : Index ds) →
  ¬ (T is ≈ 0#) → ¬ (extend k T (insert k is) ≈ 0#)
extend-preserves-nonzero k T is nz eq =
  nz (≡-subst (λ z → z ≈ 0#) (extend-insert k T is) eq)

-- Extending a tensor reflects a nonzero entry: every nonzero entry of
-- the extension at an inserted index comes from a nonzero entry of T.
extend-reflects-nonzero : ∀ k {ds} (T : Tensor ds) (is : Index ds) →
  ¬ (extend k T (insert k is) ≈ 0#) → ¬ (T is ≈ 0#)
extend-reflects-nonzero k T is nz eq =
  nz (≡-subst (λ z → z ≈ 0#) (≡-sym (extend-insert k T is)) eq)
