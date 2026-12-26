{-# OPTIONS --safe --without-K #-}
-- Example for Tensor.InvariantReconstruct: the certificate for two tensors of order 4 over two letters.
--
--   * x = 2·v[01|23] + 3·v[03|12]. The certificate accepts x (`accepted`), so x is fixed by SL₂(ℤ) (`x-invariant`). Its
--     coordinates in the basis v[02|13], v[01|23] are 3, −1 (`x-coordinates`).
--   * y is the coefficient function of the single word 0011. The certificate rejects y (`rejected`), so y is not
--     fixed by SL₂(ℤ) (`y-not-invariant`), although every letter occurs twice in 0011.
-- Both decisions compare the 16 coefficients.
module Tensor.InvariantReconstructExample where

open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Vec.Properties using (≡-dec)
open import Data.List.Base as List using (tabulate)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Integer.Base using (+_; -[1+_]; _+_; _*_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitness; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Tensor.SLAction using (Tensor)
open import Tensor.DeterminantTensor using (act-power)
open import Arithmetic.SpechtVector using (v)
open import Arithmetic.StandardTableauList using (module Standard)
open import Arithmetic.SpechtStandardExample using (mkPerm)
open import Arithmetic.SpechtStraighteningExample using (t22)
open Standard 2 2

x y : Tensor 2 4
x w = + 2 * v 2 2 (mkPerm (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) _ _) w + + 3 * v 2 2 t22 w
y w = if does (≡-dec _≟_ w (0F ∷ 0F ∷ 1F ∷ 1F ∷ [])) then + 1 else + 0

accepted : does (certify x) ≡ true
accepted = refl

rejected : does (certify y) ≡ false
rejected = refl

x-coordinates : tabulate (coordinates x) ≡ + 3 List.∷ -[1+ 0 ] List.∷ List.[]
x-coordinates = refl

x-invariant : ∀ g → det g ≡ + 1 → ∀ w → act-power g x w ≡ x w
x-invariant = toWitness {a? = invariant? x} _

y-not-invariant : ¬ (∀ g → det g ≡ + 1 → ∀ w → act-power g y w ≡ y w)
y-not-invariant = toWitnessFalse {a? = invariant? y} _
