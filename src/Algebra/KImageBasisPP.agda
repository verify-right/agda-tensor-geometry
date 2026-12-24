{-# OPTIONS --safe --without-K #-}
-- The image of a partial permutation matrix: the basis of `Algebra.KImageBasis` is the set of standard columns.
--
-- For N with ones at (ι a, κ a), a < r, the trivial equivalence N ~ N gives the basis vectors U⁻¹ e_{ι a} with
-- U = I, so  image-col a = e_{ι a}  (`pp-image-col`), and the membership witness is e_{κ a}.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_; Dec)
module Algebra.KImageBasisPP {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Data.Fin.Base using (Fin)
import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.Equivalence K as EK
open import Algebra.KCoordinateDimension K zero? inv nz1
open import Algebra.KCokernelCoordinates K zero? inv nz1
import Algebra.KImageBasis K zero? inv nz1 as KI
open import Matrix.PartialPermutation K using (PP)

module _ {m n r} {N : KB.Matrix m n} (pp : PP N r) where
  open PP pp

  -- the a-th image basis vector of N is the standard column e_{ι a}
  pp-image-col : ∀ a → KI.image-col EK.refl-equivalent pp a ≋ KI.eι EK.refl-equivalent pp a
  pp-image-col a = act-I (KI.eι EK.refl-equivalent pp a)
