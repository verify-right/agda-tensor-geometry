{-# OPTIONS --safe --without-K #-}
-- A sum over the flattened index of subset-indexed blocks is the sum over subsets of the block sums:
--   Σ_{j : Fin (total ν)} f j = Σ_{A} Σ_{l : Fin (ν A)} f (inject ν A l),
-- the outer sum being `Presentation.DeletionMatrix.sumV`. Uses `Freyd.Cokernel.sum-split` and the recursion of `total`.
open import Algebra.Bundles using (CommutativeRing)
module Finite.SubsetBlocksSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; refl; +-cong; semiring; trans)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Finite.SubsetBlocks using (total; inject)
open import Presentation.DeletionMatrix R using (sumV; Subset)
open import Matrix.Base semiring using (sum; sum-cong-≋)
open import Freyd.Cokernel semiring using (sum-split)
open import Data.Vec.Base using (_∷_; [])
open import Data.Bool.Base using (true; false)
import Relation.Binary.PropositionalEquality as ≡

sum-blocks : ∀ {m} (ν : Subset m → ℕ) (f : Fin (total ν) → Carrier) →
  sum {total ν} f ≈ sumV (λ A → sum {ν A} (λ l → f (inject ν A l)))
sum-blocks {zero} ν f = refl
sum-blocks {suc m} ν f = trans (sum-split (total (λ A → ν (false ∷ A))) (total (λ A → ν (true ∷ A))) f)
  (+-cong (sum-blocks (λ A → ν (false ∷ A)) (λ i → f (Data.Fin.Base._↑ˡ_ i _)))
          (sum-blocks (λ A → ν (true ∷ A)) (λ j → f (_ Data.Fin.Base.↑ʳ j))))
