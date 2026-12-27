{-# OPTIONS --safe --without-K #-}
-- Leg-symmetric spectra and the three single-leg cuts of a three-leg tensor.
--
-- A spectrum F is monotone under restriction.  Restriction acts legwise, so it relates S and T only
-- when their legs correspond; it never relates S to a leg permutation π S (`Tensor.LegPermutation`
-- shows only that π preserves restriction).  Hence F (π S) ≤ F S is a hypothesis on F, and it
-- cannot be derived from monotonicity.  Counterexample: F S = rank of the flattening {0} | {1,2}
-- is monotone, multiplicative on Kronecker products and 1 on ⟨1⟩, but the identity tensor of shape
-- (1,n,n) has F = 1 while its `swap₀₁` has shape (n,1,n) and F = n.
-- Strassen's spectral points are symmetric in this sense (they are invariant under permuting factors
-- of a symmetric-monoidal tensor category); the record `SymmetricSpectrum` makes the needed part
-- explicit and is the whole hypothesis of `k3-growth-cut₁′`, `k3-growth-cut₂′`.
-- These replace the pointwise hypothesis `F (π t) ≤ F t` of `Tensor.PairwiseGrowthCuts.k3-growth-cut₁/₂`,
-- which is the instance of `swap-≤`, `rot-≤` at t.
open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (Σ; _,_)
module Tensor.SymmetricSpectrum (R : CommutativeRing lzero lzero)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open import Data.Nat.Base as ℕ using (_≤_; _^_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base as V using ()
open import Data.List.Base using ([]; _∷_)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Arithmetic.PairwiseCount using (supp)
open import Tensor.Finite K.commutativeSemiring using (Tensor)
open import Tensor.RestrictionAlgebraConcrete K.commutativeSemiring using (tensorAlgebra)
open import Tensor.RestrictionSpectrum using (OrderedMonoid; Spectrum)
open import Tensor.EPRGrowth using (EPRFamily)
open import Tensor.EPRConcrete K.commutativeSemiring using (eprFamily)
open import Tensor.EPRConcrete13 K.commutativeSemiring using (eprFamily13)
open import Arithmetic.PairwiseFill R _≟_ inv using (Scalars; rk)
open import Tensor.PairwiseGrowthCuts R _≟_ inv using (k3-growth-exact)
open import Tensor.LegPermutation K.commutativeSemiring using (swap₀₁; rot)

module _ {M : OrderedMonoid} (S : Spectrum (tensorAlgebra 2) M) where
  open OrderedMonoid M
  open Spectrum S

  -- F does not increase when the legs of a three-leg tensor are permuted.
  record SymmetricSpectrum : Set where
    field
      swap-≤ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) →
               F ((d₂ V.∷ d₁ V.∷ d₃ V.∷ V.[]) , swap₀₁ t) ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
      rot-≤  : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) →
               F ((d₃ V.∷ d₁ V.∷ d₂ V.∷ V.[]) , rot t) ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)

  module _ (Sym : SymmetricSpectrum) where
    open SymmetricSpectrum Sym

    -- Cut {1} | {0,2}.
    k3-growth-cut₁′ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₁ (Σℕ (supp (rk (swap₀₁ t)))) → ∀ {θ} a →
                      θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
                      2 ^ (a * 2) ≤ Σℕ (rk (swap₀₁ t)) → θ ^ᵥ a ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
    k3-growth-cut₁′ t sc a h₁₂ h₁₃ floor = ≤-trans (k3-growth-exact S (swap₀₁ t) sc a h₁₂ h₁₃ floor) (swap-≤ t)

    -- Cut {2} | {0,1}.
    k3-growth-cut₂′ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₁ (Σℕ (supp (rk (rot t)))) → ∀ {θ} a →
                      θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
                      2 ^ (a * 2) ≤ Σℕ (rk (rot t)) → θ ^ᵥ a ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
    k3-growth-cut₂′ t sc a h₁₂ h₁₃ floor = ≤-trans (k3-growth-exact S (rot t) sc a h₁₂ h₁₃ floor) (rot-≤ t)
