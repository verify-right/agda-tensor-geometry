{-# OPTIONS --safe --without-K #-}
-- Contraction of relative size under monotone maps between valued lattices.
--
-- A monotone map is not enough: on the chain ℕ with val = id, f n = 2n is monotone
-- and doubles every relative size. What is needed is contraction of the gaps of
-- comparable elements:
--     x ≤ y  ⇒  val′ (f y) ∸ val′ (f x) ≤ val y ∸ val x.            (GapContraction)
-- For monotone f this is equivalent to contraction of relative size for all pairs:
--     rel′ (f a) (f b) ≤ rel a b.                                    (Contraction)
-- Direction ⇒ applies monotonicity to a ∧ b: f (a ∧ b) ≤ f a ∧ f b, hence
--   rel′ (f a) (f b) = val′ (f a) ∸ val′ (f a ∧ f b) ≤ val′ (f a) ∸ val′ (f (a ∧ b))
--                     ≤ val a ∸ val (a ∧ b) = rel a b.
-- Direction ⇐ takes a = y, b = x.
-- The source theorem `rel_map_le` (alpoge-lean-deobfuscated, Edition/P/Auxiliary/V/
-- ValuedModularLatticesAndCompleteness.lean, revision a642af06) assumes val (f a) = val a;
-- that is a special case (gap-preserving maps). The equivalence stated here is a finite
-- reconstruction, not a claim about the source's formulation.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Maps {c ℓ₁ ℓ₂ c′ ℓ₁′ ℓ₂′}
  (L : Lattice c ℓ₁ ℓ₂) (L′ : Lattice c′ ℓ₁′ ℓ₂′) where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (∸-monoʳ-≤; ≤-trans; ≤-reflexive)
import Relation.Binary.PropositionalEquality as P
import Lattice.Valued L as V
import Lattice.Valued L′ as V′
private
  module A = Lattice L
  module B = Lattice L′

module _ (VA : V.Valuation) (VB : V′.Valuation) where
  private
    va = V.Valuation.val VA
    vb = V′.Valuation.val VB

  module _ (f : A.Carrier → B.Carrier) (mono : ∀ {a b} → a A.≤ b → f a B.≤ f b) where

    GapContraction : Set (c ⊔ ℓ₂)
    GapContraction = ∀ {x y} → x A.≤ y → vb (f y) ∸ vb (f x) ≤ₙ va y ∸ va x

    Contraction : Set c
    Contraction = ∀ a b → V′.rel VB (f a) (f b) ≤ₙ V.rel VA a b

    gap⇒contraction : GapContraction → Contraction
    gap⇒contraction gap a b =
      P.subst₂ _≤ₙ_ (P.sym (V′.rel-meet VB (f a) (f b))) (P.sym (V.rel-meet VA a b))
        (≤-trans (∸-monoʳ-≤ (vb (f a)) (V′.Valuation.val-mono VB f∧≤))
                 (gap (A.x∧y≤x a b)))
      where
      f∧≤ : f (a A.∧ b) B.≤ (f a B.∧ f b)
      f∧≤ = B.∧-greatest (mono (A.x∧y≤x a b)) (mono (A.x∧y≤y a b))

    contraction⇒gap : Contraction → GapContraction
    contraction⇒gap contr {x} {y} h =
      P.subst₂ _≤ₙ_ (V′.rel-gap VB (mono h)) (V.rel-gap VA h) (contr y x)
