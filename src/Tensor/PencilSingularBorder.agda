{-# OPTIONS --safe --without-K #-}
-- Border rank two for pencils that are restrictions of a singular normal form (E₀₀, B).
-- The basis change taking a nonzero (hence rank-one) slice to E₀₀ is the supplied restriction
-- `Restricts (pencil E₀₀ B) T`; its existence for singular pencils over a field is not proved here.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.PencilSingularBorder {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P)) where

open CommutativeRing R using (_≈_; 0#; _*_) renaming (Carrier to K)
private
  RS = CommutativeRing.commutativeSemiring R
  PS = CommutativeRing.commutativeSemiring P
open import Tensor.Finite RS using (Tensor)
open import Tensor.Restriction RS using (Restricts)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Tensor.PencilExact RS using (pencil; shape)
open import Tensor.PencilSingular RS using (E₀₀; singular-exact; zero-pair-exact)
open import Tensor.Degeneration RS PS L using (Approx; embed; restrict)
open import Data.Fin.Base using (zero; suc)
open import Data.Sum.Base using (_⊎_)

singular-border : (∀ x y → x * y ≈ 0# → x ≈ 0# ⊎ y ≈ 0#) → (B : Matrix 2 2) →
  CommutativeRing._≈_ R (B (suc zero) (suc zero)) 0# → B zero (suc zero) * B (suc zero) zero ≈ 0# →
  ∀ {T : Tensor shape} → Restricts (pencil E₀₀ B) T → Approx T 0 2
singular-border nzd B b11 prod r = restrict r (embed (singular-exact nzd B b11 prod))

zero-pair-border : ∀ {T : Tensor shape} → Restricts (pencil (λ _ _ → 0#) (λ _ _ → 0#)) T → Approx T 0 2
zero-pair-border r = restrict r (embed zero-pair-exact)
