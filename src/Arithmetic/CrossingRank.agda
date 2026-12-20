{-# OPTIONS --safe --without-K #-}
-- A finite channel assembly `Cut m n r` (`Arithmetic.Crossing.Cut`) evaluates to a quad-indexed
-- value `eval f : Quad m n → Carrier`, through r intermediate coordinates. Reading the two row
-- indices (i,y) and the two column indices (j,z) of a `Quad m n` as a single combined index of
-- `Fin (m * n)` on each side turns `eval f` into a square matrix `flatten f`. Since `eval f`
-- already has the shape `sum (λ t → left i y t * right j z t)`, `flatten f` factors through r
-- coordinates, so its rank over any finite field is at most r (`bound`). This bounds the matrix
-- rank of a channel assembly by its channel count; it is not a claim that the bound is tight, and
-- it says nothing about the rank of the companion cut `g` in `Works f g`, whose evaluation at
-- `rev q` mixes the row and column halves of `q` and is not of the same factored form (see the
-- remark below `bound`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CrossingRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_*_; _≤_)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; uncurry)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

Field : CommutativeRing _ _
Field = record { isCommutativeRing = isField }

open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong)

open import Arithmetic.Crossing (CommutativeRing.commutativeSemiring Field)
  using (Cut; cut; eval; Quad; module Cut)

private variable m n r : ℕ

-- The quad-indexed value `eval f` reshaped as a Matrix on the combined row and column index.
flatten : Cut m n r → Matrix (m * n) (m * n)
flatten {m} {n} f p q =
  uncurry (λ i y → uncurry (λ j z → eval f ((i , j) , y , z)) (remQuot {m} n q)) (remQuot {m} n p)

channels : Cut m n r → ℕ
channels {r = r} _ = r

-- `eval f` is already of the form `sum (λ t → left i y t * right j z t)`: the left factor reads
-- off the row (i,y), the right factor the column (j,z).
rowFactor : Cut m n r → Matrix (m * n) r
rowFactor {m} f p t = uncurry (λ i y → Cut.left f i y t) (remQuot {m} _ p)

columnFactor : Cut m n r → Matrix r (m * n)
columnFactor {m} f t q = uncurry (λ j z → Cut.right f j z t) (remQuot {m} _ q)

-- The reshaped matrix is literally the product of the row and column factors.
flatten≡factor : (f : Cut m n r) → ∀ p q → flatten f p q ≡ (rowFactor f ∙ columnFactor f) p q
flatten≡factor (cut _ _) p q = refl

-- A channel assembly through r coordinates has rank at most r.
bound : (f : Cut m n r) → Solve.rank (flatten f) ≤ channels f
bound {r = r} f = subst (_≤ r) (sym (rank-cong (flatten≡factor f))) (rank-through (rowFactor f) (columnFactor f))

-- The companion cut g of `Works f g` evaluates at `rev q`, which swaps the two column halves
-- (y,z) ↦ (z,y) of the quad while keeping the two row halves (i,j) fixed. Reshaped the same way,
-- its entry at (combine i y, combine j z) is `sum (λ t → Cut.left g i z t * Cut.right g j y t)`:
-- the left factor now reads a coordinate (z) taken from the column half and the right factor a
-- coordinate (y) taken from the row half. That value is no longer a function of the row index
-- alone times a function of the column index alone, so it is not an instance of `rank-through`
-- in the same way, and no rank bound for it is proved here. This matches the external-size
-- caveat in the handoff: summing the two cuts of `Works` does not by itself bound the rank of
-- the combined wire pair by a sum of channel counts.
