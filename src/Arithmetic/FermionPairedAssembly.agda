{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
-- From the weighted coefficient identity to `Paired`.
--
-- Let tag : Fin m → Fin b select the block of the second state, and for
-- u : Fin b, a : Fin A let
--   plus  u a  have left i y k = wP i u a · YL i u a y k,   right j z k = YR j a k z,
--   minus u a  have left i z k = wM i u a · ZL i u a z k,   right j y k = ZR j a y k.
-- The weighted coefficient identity
--   C i j · δ(y,z) ≈ Σ_a ( wP i (tag j) a · Σ_k YL · YR  +  wM i (tag j) a · Σ_k ZL · ZR )
-- gives `Paired C` for the two cuts assembled by `FermionChannels.Assembly`.
-- In the fermion crossing the weights are wP = multiplier L a, wM = -multiplier L a · (-1)^(|i||j|),
-- both guarded by |i| = |j|, and the four families are Laurent-coefficient
-- matrices of the normal-ordered fields (`FermionModes.blockMode`).
--
-- Constructive counterpart of `Fermion.split` and `Fermion.split_entry` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean
-- The identity itself (Lean `CoefficientIdentity`) is not proved here.
module Arithmetic.FermionPairedAssembly {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _+_; _*_; semiring; sym; trans; +-cong; *-cong; *-assoc; refl)
open import Matrix.Base semiring using (Matrix; I; sum; sum-cong-≋; *-distribˡ-sum)
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Arithmetic.Crossing R using (Quad; rev; Cut; cut; eval)
open import Arithmetic.CrossingInverse R using (Paired)
open import Arithmetic.FermionChannels R using (scale; scaled; module Assembly)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)

private variable m n b A P Q : ℕ

record Data (m n b A P Q : ℕ) : Set c where
  field
    tag : Fin m → Fin b
    wP wM : Fin m → Fin b → Fin A → Carrier
    YL : Fin m → Fin b → Fin A → Fin n → Fin P → Carrier
    YR : Fin m → Fin A → Fin P → Fin n → Carrier
    ZL : Fin m → Fin b → Fin A → Fin n → Fin Q → Carrier
    ZR : Fin m → Fin A → Fin n → Fin Q → Carrier

module _ (D : Data m n b A P Q) where
  open Data D

  plusCut : Fin b → Fin A → Cut m n P
  plusCut u a = cut (λ i y k → wP i u a * YL i u a y k) (λ j z k → YR j a k z)

  minusCut : Fin b → Fin A → Cut m n Q
  minusCut u a = cut (λ i z k → wM i u a * ZL i u a z k) (λ j y k → ZR j a y k)

  open Assembly tag plusCut minusCut using (plus; minus; coefficient)

  evalPlus : ∀ u a i j y z → eval (plusCut u a) ((i , j) , y , z) ≈ wP i u a * sum {P} (λ k → YL i u a y k * YR j a k z)
  evalPlus u a i j y z = trans (sum-cong-≋ {P} (λ k → *-assoc _ _ _)) (sym (*-distribˡ-sum {P} _ _))

  evalMinus : ∀ u a i j y z → eval (minusCut u a) ((i , j) , z , y) ≈ wM i u a * sum {Q} (λ k → ZL i u a z k * ZR j a y k)
  evalMinus u a i j y z = trans (sum-cong-≋ {Q} (λ k → *-assoc _ _ _)) (sym (*-distribˡ-sum {Q} _ _))

  -- The weighted coefficient identity gives Paired for the assembled cuts.
  paired : (C : Matrix m m) →
    (∀ i j y z → C i j * I y z ≈
       sum {A} (λ a → wP i (tag j) a * sum {P} (λ k → YL i (tag j) a y k * YR j a k z)
                + wM i (tag j) a * sum {Q} (λ k → ZL i (tag j) a z k * ZR j a y k))) →
    Paired C plus minus
  paired C h ((i , j) , y , z) = trans (h i j y z) (sym (trans (coefficient i j y z)
    (sum-cong-≋ {A} (λ a → +-cong (evalPlus (tag j) a i j y z) (evalMinus (tag j) a i j y z)))))
