{-# OPTIONS --safe --without-K #-}
-- D(W,V) ≠ 0 forces |V| = |W| + 1, and δ(W,V) ≠ 0 forces |V| = |W|: the deletion matrix has degree −1 in the size grading.
open import Algebra.Bundles using (CommutativeRing)
module Presentation.DegreeOfD {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)
open import Algebra.Properties.Ring (CommutativeRing.ring R) using (-0#≈0#)
open import Presentation.DeletionMatrix R using (Subset; δ; D)
open import Presentation.ProductSubsets R using (size)

δ-size : ∀ {m} (W V : Subset m) → size V ≢ size W → δ W V ≈ 0#
δ-size [] [] ne with ne ≡.refl
... | ()
δ-size (false ∷ W) (false ∷ V) ne = δ-size W V ne
δ-size (false ∷ W) (true ∷ V) ne = refl
δ-size (true ∷ W) (false ∷ V) ne = refl
δ-size (true ∷ W) (true ∷ V) ne = δ-size W V (λ e → ne (≡.cong suc e))

D-size : ∀ {m} (W V : Subset m) → size V ≢ suc (size W) → D W V ≈ 0#
D-size [] [] ne = refl
D-size (false ∷ W) (false ∷ V) ne = D-size W V ne
D-size (false ∷ W) (true ∷ V) ne = δ-size W V (λ e → ne (≡.cong suc e))
D-size (true ∷ W) (false ∷ V) ne = refl
D-size (true ∷ W) (true ∷ V) ne = trans (CommutativeRing.-‿cong R (D-size W V (λ e → ne (≡.cong suc e)))) -0#≈0#
