{-# OPTIONS --safe --without-K #-}
-- Independence in a modular ℕ-valued lattice, with explicit witnesses.
-- X and Y are independent when val (X ∧ Y) = 0; the witness is that equation. For subspaces with dimension as
-- val this is X ∩ Y = 0; for observations of a uniform vector it is independence of the observed values.
--   * `additive`: val (X ∨ Y) = val X + val Y (modularity);
--   * `relative`: rel X Y = val X (nothing of X is explained by Y);
--   * `shrink`: independence passes to smaller Y′ ≤ Y (renaming into a sub-object);
--   * `symmetric`;
--   * `additive₃`: X ⊥ Y and (X ∨ Y) ⊥ Z give val (X ∨ Y ∨ Z) = val X + val Y + val Z (independent copies).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Independence {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where
open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; _+_; _∸_; z≤n)
open import Data.Nat.Properties using (+-identityʳ; n≤0⇒n≡0; m+n∸n≡m)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Lattice.Properties.Lattice L using (∧-comm)
open import Lattice.Valued L using (Valuation; rel)

module _ (V : Valuation) where
  open Valuation V

  Independent : A → A → Set
  Independent X Y = val (X ∧ Y) ≡ 0

  additive : ∀ {X Y} → Independent X Y → val (X ∨ Y) ≡ val X + val Y
  additive {X} {Y} w = P.trans (P.sym (+-identityʳ _)) (P.trans (P.cong (val (X ∨ Y) +_) (P.sym w)) (modular X Y))

  relative : ∀ {X Y} → Independent X Y → rel V X Y ≡ val X
  relative {X} {Y} w = P.trans (P.cong (_∸ val Y) (additive w)) (m+n∸n≡m (val X) (val Y))

  shrink : ∀ {X Y Y′} → Y′ ≤ Y → Independent X Y → Independent X Y′
  shrink {X} Y′≤Y w = n≤0⇒n≡0 (P.subst (val (X ∧ _) Data.Nat.Base.≤_) w
    (val-mono (∧-greatest (x∧y≤x X _) (trans (x∧y≤y X _) Y′≤Y))))
    where import Data.Nat.Base

  symmetric : ∀ {X Y} → Independent X Y → Independent Y X
  symmetric {X} {Y} w = n≤0⇒n≡0 (P.subst (val (Y ∧ X) Data.Nat.Base.≤_) w
    (val-mono (∧-greatest (x∧y≤y Y X) (x∧y≤x Y X))))
    where import Data.Nat.Base

  additive₃ : ∀ {X Y Z} → Independent X Y → Independent (X ∨ Y) Z → val ((X ∨ Y) ∨ Z) ≡ val X + val Y + val Z
  additive₃ {X} {Y} {Z} w w′ = P.trans (additive w′) (P.cong (_+ val Z) (additive w))
