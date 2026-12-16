{-# OPTIONS --safe --without-K #-}
-- Tensor products of invertible local interpolation maps.
-- A local interpolation map is a d×d matrix L with a two-sided inverse N (e.g. evaluation of degree < d coefficients at d nodes
-- with unit differences, or Hermite jets at nodes of given multiplicities). On n variables the map acts leg by leg,
--     act (L,…,L) : tables over [d]ⁿ → tables over [d]ⁿ,
-- and is inverted by act (N,…,N): `act-iso`. The proof is functoriality of `Tensor.Finite.act` (`act-comp`, `act-id`).
-- The multilinear zeta/Möbius transforms are the case d = 2, L = [[1,0],[1,1]], N = [[1,0],[−1,1]]
-- (`Arithmetic.MultilinearAct`); `zeta-iso` below recovers their round trips from the general statement.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorInterpolation {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; replicate)
open import Tensor.Finite R
open import Relation.Binary.Reasoning.Setoid setoid

-- The same matrix on every leg.
uniform : ∀ {d} → Matrix d d → ∀ n → Maps (replicate n d) (replicate n d)
uniform A zero    = []
uniform A (suc n) = A ∷ uniform A n


-- Two-sided inverse local maps give two-sided inverse tensor maps.
module _ {d} (L N : Matrix d d) (LN : L · N ≋ I {d}) (NL : N · L ≋ I {d}) where

  uniform-id : ∀ (A B : Matrix d d) → A · B ≋ I {d} → ∀ n → (uniform A n ⊙ uniform B n) ≋ᵐ idMaps (replicate n d)
  uniform-id A B AB zero    = ≋ᵐ-refl
  uniform-id A B AB (suc n) = AB ∷ uniform-id A B AB n

  act-iso : ∀ n (T : Tensor (replicate n d)) → act (uniform L n) (act (uniform N n) T) ≈ᵗ T
  act-iso n T i = trans (sym (act-comp (uniform L n) (uniform N n) T i)) (trans (act-cong (uniform-id L N LN n) (λ _ → refl) i) (act-id _ T i))

  act-iso′ : ∀ n (T : Tensor (replicate n d)) → act (uniform N n) (act (uniform L n) T) ≈ᵗ T
  act-iso′ n T i = trans (sym (act-comp (uniform N n) (uniform L n) T i)) (trans (act-cong (uniform-id N L NL n) (λ _ → refl) i) (act-id _ T i))
