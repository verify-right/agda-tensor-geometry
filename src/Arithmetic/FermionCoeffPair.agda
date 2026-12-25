{-# OPTIONS --safe --without-K #-}
-- Coefficient of a product of two homogeneous modes.
--
-- A Laurent polynomial is its coefficient function ℤ → ℤ; `mono e c` is the
-- monomial c·T^e. Let f and g be coefficient sequences of two modes in a
-- variable z, f supported at the single degree d and g at the single degree e
-- (`hf`, `hg`). If their nonzero values force the total degree d + e = B
-- (`hs`), then the coefficient of the product monomial c·T^e, c = f d · g e,
-- at degree w is f (B − w) · g w (`coeff-pair`). This recovers the second
-- exponent B − w from the prescribed degree w of the other variable.
--
-- Source: Lean private lemma `coeff_pair` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionProduct.lean
-- (the arithmetic core of `Fermion.coeff_field_pair`). The Lean statement is
-- for `C (f d) * (C (g e) * T e)`, which is `mono e (f d * g e)`.
module Arithmetic.FermionCoeffPair where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; 0ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open +-*-Solver

-- The monomial c · T^e as a coefficient function.
mono : ℤ → ℤ → ℤ → ℤ
mono e c w with e ℤP.≟ w
... | yes _ = c
... | no  _ = 0ℤ

private
  z : ∀ x → x * 0ℤ ≡ 0ℤ
  z = ℤP.*-zeroʳ

  by-sum : ∀ d e B → d + e ≡ B → d ≡ B - e
  by-sum d e B h = trans (solve 2 (λ d e → d := d :+ e :- e) refl d e) (cong (_- e) h)

  zero-of : ∀ {P : Set} x → (x ≢ 0ℤ → P) → ¬ P → x ≡ 0ℤ
  zero-of x h np with x ℤP.≟ 0ℤ
  ... | yes p = p
  ... | no  n = ⊥-elim (np (h n))

  at-e : ∀ (f g : ℤ → ℤ) d e B → (∀ b → f b ≢ 0ℤ → d ≡ b) →
         (f d ≢ 0ℤ → g e ≢ 0ℤ → d + e ≡ B) → f d * g e ≡ f (B - e) * g e
  at-e f g d e B hf hs with g e ℤP.≟ 0ℤ
  ... | yes ge0 = trans (cong (f d *_) ge0) (trans (z (f d)) (sym (trans (cong (f (B - e) *_) ge0) (z (f (B - e))))))
  ... | no  ge  with d ℤP.≟ (B - e)
  ...   | yes dB = cong (λ x → f x * g e) dB
  ...   | no  dB = trans (cong (_* g e) (zero-of (f d) (λ fd → by-sum d e B (hs fd ge)) dB))
                      (sym (trans (cong (_* g e) (zero-of (f (B - e)) (λ n → hf _ n) dB)) refl-zero))
    where refl-zero = ℤP.*-zeroˡ (g e)

-- Lean `coeff_pair`.
coeff-pair : ∀ (f g : ℤ → ℤ) d e B w → (∀ b → f b ≢ 0ℤ → d ≡ b) → (∀ b → g b ≢ 0ℤ → e ≡ b) →
             (f d ≢ 0ℤ → g e ≢ 0ℤ → d + e ≡ B) →
             mono e (f d * g e) w ≡ f (B - w) * g w
coeff-pair f g d e B w hf hg hs with e ℤP.≟ w
... | yes refl = at-e f g d e B hf hs
... | no  ew   with g w ℤP.≟ 0ℤ
...   | yes gw0 = sym (trans (cong (f (B - w) *_) gw0) (z (f (B - w))))
...   | no  gw  = ⊥-elim (ew (hg w gw))
