{-# OPTIONS --safe --without-K #-}
-- Intersection defect as a quotient size.
-- For W ≤ U ∧ V in a modular ℕ-valued lattice,
--   val U + val V = val (U ∨ V) + val W + rel (U ∧ V) W,                      (`defect`)
-- i.e. dim U + dim V − dim (U+V) − dim W = dim ((U∩V)/W), with rel (U ∧ V) W = val (U ∧ V) − val W the size of
-- the quotient (`Lattice.Valued.rel-gap`). In base change, U, V are the realised images of A, B and W the
-- realised image of A ∩ B; W ≤ U ∧ V always holds, and the defect measures how much the realised images
-- meet beyond the image of the intrinsic intersection. Example: A = ℤ(1,0), B = ℤ(1,2) reduced mod 2 give
-- U = V (one line) and W = 0, so the defect is 1 (`Integer.BaseChangeExample` in agda-linear-algebra
-- computes the ranks).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.IntersectionDefect {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where
open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (m∸n+n≡m; +-assoc; +-comm)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Lattice.Valued L using (Valuation; rel; rel-gap)

module _ (V : Valuation) where
  open Valuation V

  defect : ∀ {U V′ W} → W ≤ (U ∧ V′) → val U + val V′ ≡ val (U ∨ V′) + (val W + rel V (U ∧ V′) W)
  defect {U} {V′} {W} W≤ = P.trans (P.sym (modular U V′)) (P.cong (val (U ∨ V′) +_) (P.sym split))
    where
    split : val W + rel V (U ∧ V′) W ≡ val (U ∧ V′)
    split = P.trans (+-comm (val W) _) (P.trans (P.cong (_+ val W) (rel-gap V W≤)) (m∸n+n≡m (val-mono W≤)))
