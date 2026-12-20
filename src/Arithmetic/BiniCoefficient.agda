{-# OPTIONS --safe --without-K #-}
-- Coefficient extraction for a tensor-valued polynomial. Each evaluation
-- may use different local maps, all with the same arbitrary source.
-- Bini, Relations between exact and approximate bilinear algorithms,
-- Proposition 4.1, https://doi.org/10.1007/BF02575865
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.BiniCoefficient {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length; lookup; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Polynomial.ListRing R using (Poly; eval; coeff; eval-cong)
open import Polynomial.UnitNodeVanishing R using (Sep; Lt)
open import Arithmetic.VandermondeInverse R using (N; V; V-eval; NV; tabulate-coeff)
open import Tensor.Finite commutativeSemiring
open import Tensor.Restriction commutativeSemiring using (Restricts; maps; witness; restricts-congʳ)
open import Arithmetic.CopyRestriction commutativeSemiring using (at; ⟨_⟩⊗_; weighted-copy-restricts)
open import Arithmetic.BinomialGrouping commutativeSemiring using (family; at-family)
open import Matrix.Base semiring using (·-assoc)

module Nodes (xs : List Carrier) (sep : Sep xs) where
  private
    d = length xs
    W = N xs sep

  recover : (p : Poly) → Lt d p → (a : Fin d) →
    sum (λ j → W a j * eval p (lookup xs j)) ≈ coeff p (toℕ a)
  recover p small a = trans (sum-cong-≋ {d} (λ j → *-cong refl (sym (value j))))
    (trans (sym (·-assoc W (V xs sep) column a Data.Fin.Base.zero))
      (trans (sum-cong-≋ {d} (λ k → *-cong (NV xs sep a k) refl)) (delta-left a c₀)))
    where
    c₀ : Fin d → Carrier
    c₀ k = coeff p (toℕ k)
    column : Matrix d 1
    column k _ = c₀ k
    value : ∀ j → sum (λ k → V xs sep j k * c₀ k) ≈ eval p (lookup xs j)
    value j = trans (V-eval xs sep c₀ j) (eval-cong (lookup xs j) (tabulate-coeff d p small))

  extract : ∀ {e b es ds} (T : Tensor (b ∷ ds)) (P : Index (e ∷ es) → Poly) →
    (∀ x → Lt d (P x)) →
    (∀ j → Restricts T (λ x → eval (P x) (lookup xs j))) →
    (a : Fin d) → Restricts (⟨ d ⟩⊗ T) (λ x → coeff (P x) (toℕ a))
  extract {e} {b} {es} {ds} T P small h a = restricts-congʳ proof
    (weighted-copy-restricts (W a) (family (G a) G) T)
    where
    G : Fin d → Maps (e ∷ es) (b ∷ ds)
    G j = maps (h j)
    proof : (λ x → sum (λ j → W a j *
      act (at (family (G a) G) j) T x))
      ≈ᵗ (λ x → coeff (P x) (toℕ a))
    proof x = trans (sum-cong-≋ {d} (λ j → *-cong refl
      (trans (reflexive (E.cong (λ M → act M T x) (at-family (G a) G j))) (witness (h j) x))))
      (recover (P x) (small x) a)
