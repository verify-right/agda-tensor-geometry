{-# OPTIONS --safe --without-K #-}
-- Coordinate slices over any set of legs, and contraction of a single leg with a covector.
--
-- Both are instances of `Tensor.LegContraction.contract`:
--   * `slice L ι T`, the slice P^(L)_ι T, fixes the legs of L at the index ι : Index (Sel ds L) and deletes
--     them: `slice-entry` says slice L ι T j = T(ι, j).  Its covectors are the unit rows `unitCov`.
--   * `contract1 k u T` contracts the single leg k with the covector u and deletes it.
-- Each comes with a restriction witness (`slice-restricts`, `contract1-restricts`): one matrix per leg, which
-- is a 0/1 row on a deleted leg (the unit row, resp. u itself) and the identity on the others.
-- Over a commutative semiring.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegSlice {c ℓ} (R : CommutativeSemiring c ℓ) where


open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length; lookup)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Unit.Polymorphic using () renaming (⊤ to ⊤ᶜ; tt to ttᶜ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Restriction R using (Restricts)
open import Tensor.LegContraction R

-- The unit rows at ι.
unitCov : ∀ {ds} (L : Mask ds) → Index (Sel ds L) → Cov L
unitCov {[]}     _            _        = ttᶜ
unitCov {d ∷ ds} (true  , L)  (i , ι)  = I i , unitCov L ι
unitCov {d ∷ ds} (false , L)  ι        = unitCov L ι

slice : ∀ {ds} (L : Mask ds) → Index (Sel ds L) → Tensor ds → Tensor (Unsel ds L)
slice L ι = contract L (unitCov L ι)

slice-entry : ∀ {ds} (L : Mask ds) (ι : Index (Sel ds L)) (T : Tensor ds) (j : Index (Unsel ds L)) →
  slice L ι T j ≈ T (mergeT L ι j)
slice-entry {[]}     _            _        T tt       = refl
slice-entry {d ∷ ds} (true  , L)  (i , ι)  T j        = begin
  sum {d} (λ i′ → I i i′ * slice L ι (tail-at T i′) j)
    ≈⟨ delta-left i (λ i′ → slice L ι (tail-at T i′) j) ⟩
  slice L ι (tail-at T i) j
    ≈⟨ slice-entry L ι (tail-at T i) j ⟩
  T (i , mergeT L ι j) ∎
slice-entry {d ∷ ds} (false , L)  ι        T (j , js) = slice-entry L ι (tail-at T j) js

-- T restricts to each of its slices, embedded with dimension-1 legs in place of L.
slice-restricts : ∀ {ds} (L : Mask ds) (ι : Index (Sel ds L)) (T : Tensor ds) →
  Restricts T (λ x → slice L ι T (dropIx L x))
slice-restricts L ι = contract-restricts L (unitCov L ι)

-- One covector u on the leg k, none elsewhere.
noCov : (ds : Shape) → Cov (noMask ds)
noCov []       = ttᶜ
noCov (d ∷ ds) = noCov ds

unitMaskCov : (ds : Shape) (k : Fin (length ds)) → (Fin (lookup ds k) → Carrier) → Cov (unitMask ds k)
unitMaskCov []       ()
unitMaskCov (d ∷ ds) zero    u = u , noCov ds
unitMaskCov (d ∷ ds) (suc k) u = unitMaskCov ds k u

-- Contract the leg k with the covector u; the result has the shape `ds` without leg k.
contract1 : ∀ ds (k : Fin (length ds)) → (Fin (lookup ds k) → Carrier) → Tensor ds → Tensor (Unsel ds (unitMask ds k))
contract1 ds k u = contract (unitMask ds k) (unitMaskCov ds k u)

contract1-restricts : ∀ ds (k : Fin (length ds)) (u : Fin (lookup ds k) → Carrier) (T : Tensor ds) →
  Restricts T (λ x → contract1 ds k u T (dropIx (unitMask ds k) x))
contract1-restricts ds k u = contract-restricts (unitMask ds k) (unitMaskCov ds k u)
