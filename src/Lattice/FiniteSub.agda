{-# OPTIONS --safe --without-K #-}
-- A finite sublattice presented by an enumeration closed under joins and meets.
--
-- Given a lattice L, an enumeration elem : Fin N → L and closure maps jn, mt with elem (jn i j) ≈ elem i ∨ elem j and
-- elem (mt i j) ≈ elem i ∧ elem j, the indices Fin N form a lattice (`sub`) with the order and equality of their
-- elements. A valuation on L restricts to `sub` (`valuation`), preserving strictness (`strict`). In `sub` the
-- enumeration is the identity, so it is complete; it is repetition-free when elem is (`Lattice.BirkhoffValuation`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Lattice.FiniteSub {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂)
  (N : ℕ) (elem : Fin N → Lattice.Carrier L) (jn mt : Fin N → Fin N → Fin N)
  (jn-ok : ∀ i j → Lattice._≈_ L (elem (jn i j)) (Lattice._∨_ L (elem i) (elem j)))
  (mt-ok : ∀ i j → Lattice._≈_ L (elem (mt i j)) (Lattice._∧_ L (elem i) (elem j))) where

open Lattice L renaming (Carrier to A)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Lattice.Valued using (Valuation; Strict)

_≈′_ _≤′_ : Fin N → Fin N → Set _
i ≈′ j = elem i ≈ elem j
i ≤′ j = elem i ≤ elem j

sub : Lattice _ _ _
sub = record
  { Carrier = Fin N ; _≈_ = _≈′_ ; _≤_ = _≤′_ ; _∨_ = jn ; _∧_ = mt
  ; isLattice = record
    { isPartialOrder = record
      { isPreorder = record
        { isEquivalence = record { refl = Eq.refl ; sym = Eq.sym ; trans = Eq.trans }
        ; reflexive = reflexive ; trans = trans }
      ; antisym = antisym }
    ; supremum = λ i j →
        trans (x≤x∨y (elem i) (elem j)) (reflexive (Eq.sym (jn-ok i j))) ,
        trans (y≤x∨y (elem i) (elem j)) (reflexive (Eq.sym (jn-ok i j))) ,
        λ k li lj → trans (reflexive (jn-ok i j)) (∨-least li lj)
    ; infimum = λ i j →
        trans (reflexive (mt-ok i j)) (x∧y≤x (elem i) (elem j)) ,
        trans (reflexive (mt-ok i j)) (x∧y≤y (elem i) (elem j)) ,
        λ k li lj → trans (∧-greatest li lj) (reflexive (Eq.sym (mt-ok i j))) } }

module _ (V : Valuation L) where
  open Valuation V
  import Data.Nat.Properties as ℕP

  private
    val-≈ : ∀ {x y} → x ≈ y → val x P.≡ val y
    val-≈ e = ℕP.≤-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

  valuation : Valuation sub
  valuation = record
    { val = λ i → val (elem i)
    ; val-mono = val-mono
    ; modular = λ i j → P.trans (P.cong₂ Data.Nat.Base._+_ (val-≈ (jn-ok i j)) (val-≈ (mt-ok i j))) (modular (elem i) (elem j)) }
    where import Data.Nat.Base

  strict : Strict L V → Strict sub valuation
  strict s l e = s l e
