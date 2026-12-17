{-# OPTIONS --safe --without-K #-}
-- Triangular nilpotence in a ring: if F₀ = 0, Fₙ = 1 and a F_{k+1} = F_k a F_{k+1} for k < n
-- (a lowers the filtration F), then aᵏ F_k = 0 for all k ≤ n (`lowers`), hence aⁿ = 0 (`nilpotent`).
-- With a = δh this supplies the bound for `Algebra.Perturbation.Nilpotent` (cf. TauCeti,
-- Algebra/Homology/Contraction/Perturbation/Triangular.lean: δ lowers a filtration that h preserves).
open import Algebra.Bundles using (Ring)
module Algebra.TriangularNilpotent {c ℓ} (R : Ring c ℓ) where

open Ring R
open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Algebra.GeometricInverse R using (q)

module _ (a : Carrier) (n : ℕ) (F : ℕ → Carrier) (F0 : F 0 ≈ 0#) (Fn : F n ≈ 1#)
         (lower : ∀ k → k < n → a * F (suc k) ≈ (F k * a) * F (suc k)) where

  -- aᵏ⁺¹ = aᵏ a
  private
    qa : ∀ j → q a (suc j) ≈ q a j * a
    qa zero = trans (*-identityʳ a) (sym (*-identityˡ a))
    qa (suc j) = trans (*-congˡ (qa j)) (sym (*-assoc _ _ _))

  lowers : ∀ k → k Data.Nat.Base.≤ n → q a k * F k ≈ 0#
  lowers zero _ = trans (*-identityˡ _) F0
  lowers (suc k) le = begin′
    where
    open import Relation.Binary.Reasoning.Setoid setoid
    -- q a (k+1) F (k+1) = q a k (a F (k+1)) = q a k F k a F (k+1) = 0
    begin′ : q a (suc k) * F (suc k) ≈ 0#
    begin′ = trans (*-congʳ (qa k)) (trans (*-assoc _ _ _)
      (trans (*-congˡ (lower k le)) (trans (sym (*-assoc _ _ _)) (trans (*-congʳ (sym (*-assoc _ _ _)))
        (trans (*-congʳ (*-congʳ (lowers k (NP.<⇒≤ le)))) (trans (*-congʳ (zeroˡ a)) (zeroˡ _)))))))

  nilpotent : q a n ≈ 0#
  nilpotent = trans (sym (*-identityʳ _)) (trans (*-congˡ (sym Fn)) (lowers n NP.≤-refl))
