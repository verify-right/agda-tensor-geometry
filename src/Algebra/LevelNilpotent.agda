{-# OPTIONS --safe --without-K #-}
-- Nilpotence from a level function (generic acyclic-matching lemma; conditional Case C of atg_11_2 §1).
--
-- Let a be a linear endomorphism of Rⁿ and lev : Fin n → ℕ a level function with lev i < N for all i. Suppose the matrix
-- of a has only entries raising the level strictly: Mᵢⱼ = (a eⱼ)ᵢ = 0 whenever lev i ≤ lev j (`raises`). Then a maps
-- vectors supported on levels ≥ m to vectors supported on levels ≥ m+1 (`step`), so aᵏ x is supported on levels ≥ k and
--   a^N = 0                                                             (`nilpotent`)
-- in the endomorphism ring, with the explicit bound N = the number of levels. `Algebra.Perturbation.Nilpotent.perturbed`
-- then needs only this bound for a = δh (`perturbed-by-levels`).
-- The matching and the verification of the level condition for a concrete construction (e.g. an acyclic algebraic Morse
-- matching) are source-dependent and are not supplied here.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.LevelNilpotent {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Level
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction)
open import Algebra.LinearMap R using (Linear; matrixOf; act-matrixOf)
open import Algebra.MatrixContraction R using (V; act)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using () renaming (sum-replicate-zero to sum-zero)
import Algebra.EndomorphismRing as ER
import Algebra.GeometricInverse as GI

module _ {n N : ℕ} (lev : Fin n → ℕ) (lev<N : ∀ i → lev i < N)
  (a : AddMap (V n) (V n)) (lin : Linear a)
  (raises : ∀ i j → lev i ≤ lev j → matrixOf a i j ≈ 0#) where

  -- Support on levels ≥ m.
  Supp : ℕ → (Fin n → Carrier) → Set ℓ
  Supp m z = ∀ i → lev i < m → z i ≈ 0#

  step : ∀ m z → Supp m z → Supp (suc m) (a ⟨$⟩ z)
  step m z sz i lt = trans (sym (act-matrixOf a lin z i)) (trans (sum-cong-≋ {n} term) (sum-zero n))
    where
    term : ∀ j → matrixOf a i j * z j ≈ 0#
    term j with lev j NP.<? m
    ... | yes lj = trans (*-congˡ (sz j lj)) (zeroʳ _)
    ... | no ¬lj = trans (*-congʳ (raises i j (NP.≤-trans (NP.≤-pred lt) (NP.≮⇒≥ ¬lj)))) (zeroˡ _)

  power : ∀ k z → Supp k (GI.q (ER.End (V n)) a k ⟨$⟩ z)
  power zero z i ()
  power (suc k) z = step k _ (power k z)

  nilpotent : ER._≈E_ (V n) (GI.q (ER.End (V n)) a N) (ER.0E (V n))
  nilpotent z i = power N z i (lev<N i)

-- Conditional perturbation: for a special contraction c of (Rⁿ, d), a perturbation δ with (d + δ)² = d², and level data for
-- a = δ·h (h the homotopy of c), the perturbed contraction of `Algebra.Perturbation.Nilpotent` exists with the explicit
-- series length N.
open import Algebra.Bundles using (AbelianGroup)
module Perturbed {n Nlev : ℕ} (lev : Fin n → ℕ) (lev<N : ∀ i → lev i < Nlev) {b ℓb} {NG : AbelianGroup b ℓb}
  {d : AddMap (V n) (V n)} {dN : AddMap NG NG} (c : SpecialContraction (V n) NG d dN) (δ : AddMap (V n) (V n))
  (pert : ER._≈E_ (V n) (ER._+E_ (V n) (ER._+E_ (V n) (ER._*E_ (V n) d δ) (ER._*E_ (V n) δ d)) (ER._*E_ (V n) δ δ)) (ER.0E (V n)))
  (lin : Linear (ER._*E_ (V n) δ (SpecialContraction.h c)))
  (raises : ∀ i j → lev i ≤ lev j → matrixOf (ER._*E_ (V n) δ (SpecialContraction.h c)) i j ≈ 0#) where
  open import Algebra.Perturbation {M = V n} {N = NG} using (module Nilpotent)
  open Nilpotent c δ pert Nlev (nilpotent lev lev<N (ER._*E_ (V n) δ (SpecialContraction.h c)) lin raises) public
