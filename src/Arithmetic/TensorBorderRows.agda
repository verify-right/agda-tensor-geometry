{-# OPTIONS --safe --without-K #-}
-- A border decomposition over a coefficient extension yields genuine
-- restriction rows on placed three-tensors over the original semiring.
-- The exact power bound is Tensor.BorderPower.power-bound.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.TensorBorderRows {c ℓ} (R P : CommutativeSemiring c ℓ)
    (L : Tensor.Coefficients.Laws R P) where

open import Algebra.StrassenPreorder using (pow)
open import Arithmetic.TensorRestrictionSemiring R 3
  using (PTensor; tensorSemiring; _,ᵖ_; _⊗_; _≳_)
open import Arithmetic.TensorStrassenNat R using (natT; natCast-mono; natT-restricts; ≲-trans)
open import Tensor.Finite R using (Tensor)
open import Tensor.Legwise using (module Ops)
open Ops R using (power)
open import Tensor.BorderPower R P L using (power-bound)
open import Tensor.Degeneration R P L using (Approx)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
open import Data.List.Base using ([]; _∷_)
import Data.Vec.Base as V
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; subst)

place : ∀ {a b d} → Tensor (a ∷ b ∷ d ∷ []) → PTensor
place {a} {b} {d} T = (a V.∷ b V.∷ d V.∷ V.[]) ,ᵖ T

-- Both zippers reduce to three leg constructors and the empty zipper.
placed-power : ∀ {a b d} (T : Tensor (a ∷ b ∷ d ∷ [])) k →
  place (power T k) ≡ pow tensorSemiring (place T) k
placed-power T zero = refl
placed-power T (suc k) = cong (place T ⊗_) (placed-power T k)

border-row : ∀ {a b d h r} {T : Tensor (a ∷ b ∷ d ∷ [])} → Approx T h r →
  ∀ k → natT ((r ^ k) * (suc (k * h) ^ 2)) ≳ pow tensorSemiring (place T) k
border-row {h = h} {r} {T} ap k with power-bound ap k
... | s , dec , le = subst (natT ((r ^ k) * (suc (k * h) ^ 2)) ≳_)
  (placed-power T k) (≲-trans (natT-restricts dec) (natCast-mono le))
