{-# OPTIONS --safe --without-K #-}
-- The deletion matrix indexed by Fin (2^m) (`Presentation.SubsetIndex`), as a `Matrix.Base` matrix:
-- `Dfin {m} u w = D (dec {m} u) (dec {m} w)`, and `Dfin² ≋ 0` (`Dfin-square`) from `DeletionMatrix.DD`.
open import Algebra.Bundles using (CommutativeRing)
module Presentation.DeletionMatrixFin {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Matrix.Base semiring using (Matrix; _·_; _≋_)
open import Presentation.DeletionMatrix R using (D; DD; sumV-cong)
open import Presentation.SubsetIndex using (enc; dec; dec-enc)
open Presentation.SubsetIndex.Sums R using (sum-dec)
import Presentation.SubsetIndex
import Relation.Binary.PropositionalEquality as P

Dfin : ∀ {m} → Matrix (2 ^ m) (2 ^ m)
Dfin {m} u w = D (dec {m} u) (dec {m} w)

Dfin-square : ∀ {m} → _≋_ {2 ^ m} {2 ^ m} (_·_ {2 ^ m} {2 ^ m} {2 ^ m} (Dfin {m}) (Dfin {m})) (λ _ _ → 0#)
Dfin-square {m} u w =
  trans (sum-dec {m} (λ v → Dfin {m} u v * Dfin {m} v w))
  (trans (sumV-cong {m} (λ V → P.subst (λ X → D (dec {m} u) X * D X (dec {m} w) ≈ D (dec {m} u) V * D V (dec {m} w)) (P.sym (dec-enc V)) refl))
         (DD (dec {m} u) (dec {m} w)))
