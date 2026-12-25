{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
module Arithmetic.FermionLevelTerm {c ℓ} (R : CommutativeRing c ℓ) (M : ℕ) where

-- Telescoping on N-tuples of states and the decomposition of the identity
-- by total creation level.
--
-- Lean source: `Fermion.sum_levelTerm` and the step `Fintype.prod_sum` in
-- abc-lean/src/Lib/Combinatorics/FermionSplit.lean, over
-- `Fermion.sum_annihilateLetter_mul_createDifference`
-- (abc-lean/src/Lib/Combinatorics/Fermion.lean).  The Lean proofs are
-- classical hints only.
--
-- Differences from Lean: tuples, words and level vectors are `Vec`, not
-- `Fin N → _` (equivalent by `lookup`/`tabulate`); operators act on
-- functions of tuples (the value at h of the operator applied to f), not
-- as matrices; the identity is stated for every function f of tuples that
-- vanishes when some slot has energy ≥ M, and the indicator of a low tuple
-- g (Lean's matrix entry at g) is the special case.

open CommutativeRing R hiding (zero)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionLetters R
open import Arithmetic.FermionTelescope R M
open Letters (2 ℕ.* M)
open import Arithmetic.FermionTensorSum R (State N)
open import Arithmetic.FermionOperators R using (act)
open import Data.Nat.Base using (_<_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; suc; inject₁; combine)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Vec.Properties using (≡-dec)
open import Algebra.Properties.Ring ring using (-0#≈0#)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Matrix.Base semiring using (I; sum-zero)
open import Finite.SumRing R using (sum-cong)
open import Relation.Binary.Reasoning.Setoid setoid

-- One slot: annihilate the letter x, then raise by the difference at level j to the letter y.
slot : Fin 2 × Fin 2 → Fin (2 ℕ.* M) → Op
slot (x , y) j f = difference j y (annihilate x f)

low : State N → Set
low s = energy s < M

high : State N → Set
high s = M ≤ energy s

private
  ann-vanish : ∀ x (f : State N → Carrier) → (∀ s → f s ≈ 0#) → ∀ h → annihilate x f h ≈ 0#
  ann-vanish x f e h = trans
    (sum-cong (λ (k : Fin (ℕ.suc (2 ℕ.* M))) → act-zero false (combine k x) f h (λ z _ → e z)))
    (sum-zero (ℕ.suc (2 ℕ.* M)))

  create-vanish : ∀ k y (g : State N → Carrier) → (∀ s → g s ≈ 0#) → ∀ h → create k y g h ≈ 0#
  create-vanish k y g e h = act-zero true (combine k y) g h (λ z _ → e z)

slot-vanish : ∀ d a (f : State N → Carrier) → (∀ s → f s ≈ 0#) → ∀ h → slot d a f h ≈ 0#
slot-vanish (x , y) j f e h = trans
  (+-cong (create-vanish (suc j) y (annihilate x f) (ann-vanish x f e) h)
          (-‿cong (create-vanish (inject₁ j) y (annihilate x f) (ann-vanish x f e) h)))
  (trans (+-cong refl -0#≈0#) (+-identityʳ 0#))

slot-sum : ∀ d (g : State N → Carrier) → (∀ s → high s → g s ≈ 0#) → ∀ h → low h →
  sum (λ (j : Fin (2 ℕ.* M)) → slot d j g h) ≈ I (proj₂ d) (proj₁ d) * g h
slot-sum (x , y) g hg h lh = telescope x y g h lh hg

coef : Fin 2 × Fin 2 → Carrier
coef d = I (proj₂ d) (proj₁ d)

open Tensor (2 ℕ.* M) (Fin 2 × Fin 2) slot coef low high public

state-≟ : DecidableEquality (State N)
state-≟ = ≡-dec _≟ᵇ_

low-high : ∀ {s} → low s → high s → ⊥
low-high l h = ℕP.<⇒≱ l h

open Indicator slot-vanish slot-sum state-≟ (λ {s} l h → low-high {s} l h) public
