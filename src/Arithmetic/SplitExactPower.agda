{-# OPTIONS --safe --without-K #-}
-- A perfect split (no low error) stays perfect under Kronecker
-- amplification to every power.
--
-- For P : Split d Y, `Integer.TwoError.amplify P k` is the split of
-- `power k Y` (the k-fold Kronecker power of Y) built by tensoring P with
-- itself k times: `amplify P 0` splits the 1×1 unit matrix trivially, and
-- `amplify P (suc k) = tensor P (amplify P k)`. Its corrected approximation
-- `C (amplify P k)` obeys the same recursion as `power k (C P)`
-- (`Matrix.Kronecker.power`), so the two agree identically (`amplify-C`).
--
-- If C P ≡ Y entrywise — the split already reproduces Y exactly, so its low
-- error L P is zero — then `power-cong` transports this equality along the
-- power, giving C (amplify P k) ≡ power k Y entrywise for every k. Hence the
-- low error of amplify P k, (power k Y) − C (amplify P k), is the zero
-- matrix, its energy is 0, and the relative tolerance `Within 0 0` holds
-- for amplify P k at every k.
--
-- The high error G (amplify P k) is untouched: amplification need not keep
-- G divisible by a sharper power of two, and no claim is made about it.
--
-- Context. "Arithmetic tensor geometry" (OpenAI, December 11, 2026 edition)
-- builds Y^{⊗n} = Zₙ + Gₙ + Lₙ by repeated Kronecker amplification; this is
-- the degenerate case where the base split already has Lₙ = 0, so every
-- amplified power is exact up to the high error alone:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
--
-- `Split`, `amplify`, `tensor` and `Within` are `Integer.TwoError`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda).
-- `power` and `power-cong` are `Matrix.Kronecker`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Kronecker.agda).
-- `energy` is `Matrix.Frobenius`, instantiated at the integers exactly as
-- `Integer.TwoError` and the sibling `Arithmetic.Split*` modules
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda).
module Arithmetic.SplitExactPower where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Integer.TwoError using (Split; amplify; module Split)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R
  using (Matrix; _⊗_; power; power-cong; ⊗-cong; _≋_; ≋-refl; sum-cong-≋; sum-zero)
open import Matrix.Frobenius R using (energy)
open Split

private
  self-sub : ∀ a → a - a ≡ + 0
  self-sub = solve-∀

------------------------------------------------------------------------
-- The corrected approximation of an amplified split is the power of the
-- original corrected approximation

-- C (amplify P k) and power k (C P) obey the same recursion: both are the
-- 1×1 unit matrix at k = 0, and both tensor C P with the previous step at
-- k + 1 (`C (tensor P Q) ≡ C P ⊗ C Q` holds definitionally, by projecting
-- the `tensor` construction in `Integer.TwoError`).
amplify-C : ∀ {m n d} {Y : Matrix m n} (P : Split d Y) k →
  C (amplify P k) ≋ power k (C P)
amplify-C P zero x y = refl
amplify-C P (suc k) = ⊗-cong {A = C P} {A′ = C P} ≋-refl (amplify-C P k)

------------------------------------------------------------------------
-- A perfect split stays perfect under amplification

module _ {m n d} {Y : Matrix m n} (P : Split d Y) (perfect : C P ≋ Y) where

  -- C (amplify P k) agrees with power k Y entrywise, by combining the
  -- recursion above with `power-cong` applied to the hypothesis.
  amplify-C-exact : ∀ k → C (amplify P k) ≋ power k Y
  amplify-C-exact k x y = trans (amplify-C P k x y) (power-cong k perfect x y)

  -- The low error of amplify P k vanishes entrywise.
  amplify-L-zero : ∀ k x y → L (amplify P k) x y ≡ + 0
  amplify-L-zero k x y = trans (cong (power k Y x y -_) (amplify-C-exact k x y))
    (self-sub (power k Y x y))

  -- A matrix with every entry 0 has energy 0: energy A = Σᵢ Σⱼ (A i j)²,
  -- and 0² = 0.
  private
    energy-zero : ∀ {p q} (A : Matrix p q) → (∀ x y → A x y ≡ + 0) → energy A ≡ + 0
    energy-zero {p} {q} A allZero =
      trans (sum-cong-≋ {p} (λ x → sum-cong-≋ {q} (λ y →
               trans (cong (A x y *_) (allZero x y)) (Z.*-zeroʳ (A x y)))))
        (trans (sum-cong-≋ {p} (λ x → sum-zero q)) (sum-zero p))

  amplify-energy-zero : ∀ k → energy (L (amplify P k)) ≡ + 0
  amplify-energy-zero k = energy-zero (L (amplify P k)) (amplify-L-zero k)

  -- Every amplified power satisfies the relative tolerance Within 0 0:
  -- Within 0 0 unfolds to + 1 * energy L ≤ + 0 * energy (power k Y), and
  -- both sides compute to + 0.
  amplify-within : ∀ k → Within (amplify P k) 0 0
  amplify-within k = Z.≤-reflexive (trans
    (cong (+ 1 *_) (amplify-energy-zero k))
    (sym (Z.*-zeroˡ (energy (power k Y)))))
