{-# OPTIONS --safe --without-K #-}
-- The inclusion ι : ℤ → ℚ, ι z = z/1, is a ring homomorphism (stdlib `ℚ` is in reduced form,
-- so the proofs go through the unnormalised rationals `toℚᵘ`, where equality is
-- cross-multiplication).
module Arithmetic.RationalInclusion where

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Coprimality using (sym; 1-coprimeTo)
open import Data.Rational.Base as ℚ using (ℚ; mkℚ; toℚᵘ)
import Data.Rational.Unnormalised.Base as ℚᵘ
import Data.Rational.Unnormalised.Properties as ℚᵘP
open import Data.Rational.Properties as ℚP
  using (toℚᵘ-injective; toℚᵘ-homo-+; toℚᵘ-homo-*; toℚᵘ-homo‿-)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open ℚᵘ using (mkℚᵘ; *≡*)

ι : ℤ → ℚ
ι z = mkℚ z 0 (sym (1-coprimeTo _))

private
  ι-toℚᵘ : ∀ z → toℚᵘ (ι z) ≡ mkℚᵘ z 0
  ι-toℚᵘ z = refl

  lift≃ : ∀ {x y : ℚ} → toℚᵘ x ℚᵘ.≃ toℚᵘ y → x ≡ y
  lift≃ = toℚᵘ-injective

open import Data.Integer.Tactic.RingSolver using (solve-∀)

private
  ring+ : ∀ a b → (a ℤ.+ b) ℤ.* (+ 1 ℤ.* + 1) ≡ (a ℤ.* + 1 ℤ.+ b ℤ.* + 1) ℤ.* + 1
  ring+ = solve-∀
  ring* : ∀ a b → (a ℤ.* b) ℤ.* (+ 1 ℤ.* + 1) ≡ (a ℤ.* b) ℤ.* + 1
  ring* = solve-∀

ι-+ : ∀ a b → ι (a ℤ.+ b) ≡ ι a ℚ.+ ι b
ι-+ a b = lift≃ (ℚᵘP.≃-trans (*≡* (ring+ a b)) (ℚᵘP.≃-sym (toℚᵘ-homo-+ (ι a) (ι b))))

ι-* : ∀ a b → ι (a ℤ.* b) ≡ ι a ℚ.* ι b
ι-* a b = lift≃ (ℚᵘP.≃-trans (*≡* (ring* a b)) (ℚᵘP.≃-sym (toℚᵘ-homo-* (ι a) (ι b))))

ι-neg : ∀ a → ι (ℤ.- a) ≡ ℚ.- ι a
ι-neg a = lift≃ (ℚᵘP.≃-sym (toℚᵘ-homo‿- (ι a)))

ι-0 : ι (+ 0) ≡ ℚ.0ℚ
ι-0 = refl

ι-1 : ι (+ 1) ≡ ℚ.1ℚ
ι-1 = refl
