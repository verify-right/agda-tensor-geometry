{-# OPTIONS --safe --without-K #-}
-- Extend a map family (Tensor.Finite's `Maps`) by identity matrices at
-- the k fresh singleton legs added by Arithmetic.UnitPrefix, and show
-- this extension commutes with `extend` and lifts `Restricts`.
-- Eto, The Integers We Thought We Knew, §3 (site relabelling) and
-- Appendix A.1(a) (auxiliary points added before a submodularity push).
-- https://hexagonmath.org/pdf/2612.04265v1#page=8
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.UnitMapPrefix {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Tensor.Restriction R using (Restricts)
open import Tensor.RestrictionCategory R using (restricts-map)
open import Arithmetic.UnitPrefix R public

------------------------------------------------------------------------
-- Map-level extension

-- Extend a map family by k fresh identity matrices on singleton legs,
-- in front: each fresh leg is read off trivially (Fin 1 has a single
-- element, so its identity matrix is the only matrix of that shape
-- that could act there) and the original family As acts unchanged on
-- the rest.
unitMaps : (k : ℕ) {es ds : Shape} → Maps es ds → Maps (unitPrefix k es) (unitPrefix k ds)
unitMaps zero    As = As
unitMaps (suc k) As = I {1} ∷ unitMaps k As

------------------------------------------------------------------------
-- Commutation with `extend`

-- Acting with the extended family on an extended tensor reproduces,
-- at every index, the extension of acting with the original family on
-- the original tensor. The fresh legs contribute only a single I
-- entry (`delta-left`, the same computation underlying `act-id`'s
-- singleton-leg case); the induction hypothesis handles the rest.
act-unitMaps-extend : ∀ k {es ds} (As : Maps es ds) (T : Tensor ds) (js : Index (unitPrefix k es)) →
  act (unitMaps k As) (extend k T) js ≈ extend k (act As T) js
act-unitMaps-extend zero    As T js       = refl
act-unitMaps-extend (suc k) As T (j , js) =
  trans (delta-left j (λ _ → act (unitMaps k As) (extend k T) js))
        (act-unitMaps-extend k As T js)

-- The same statement as tensor equality `≈ᵗ`, the form used when
-- composing with other `≈ᵗ`-respecting constructions such as
-- `restricts-congʳ`.
act-unitMaps-extend-≈ᵗ : ∀ k {es ds} (As : Maps es ds) (T : Tensor ds) →
  act (unitMaps k As) (extend k T) ≈ᵗ extend k (act As T)
act-unitMaps-extend-≈ᵗ k As T js = act-unitMaps-extend k As T js

------------------------------------------------------------------------
-- Lifting `Restricts`

-- `Restricts` lifts along `extend`: a restriction S ≥ T (witnessed by
-- As, with act As S ≈ᵗ T) extends to a restriction of the k-fold
-- unit-prefixed tensors, witnessed by the identity-extended family
-- `unitMaps k As`.
extend-restricts : ∀ k {ds es} {S : Tensor ds} {T : Tensor es} →
  Restricts S T → Restricts (extend k S) (extend k T)
extend-restricts k = restricts-map (unitMaps k) (extend k) (extend k) (λ e js → e (drop k js)) (act-unitMaps-extend k)
