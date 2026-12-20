{-# OPTIONS --safe --without-K #-}
-- Two legs, natural-number values. The order hypotheses are proved
-- here. The normalized price itself is a parameter.
module Arithmetic.WordPriceLowerExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _^_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.List.Base using ([]; _∷_)
open import Algebra.Bundles using (CommutativeSemiring)
import Algebra.Properties.Semiring.Exp
import Relation.Binary.PropositionalEquality as E
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open import Arithmetic.LinearOverheadExample using (counts)
open import Arithmetic.PolynomialFactor using (absorb)
open import Data.Product.Base using (proj₁)

private
  V = N.+-*-commutativeSemiring
  module Exp = Algebra.Properties.Semiring.Exp (CommutativeSemiring.semiring V)

  powers : ∀ a n → (a Exp.^ n) E.≡ a ^ n
  powers a zero = E.refl
  powers a (suc n) = E.cong (Data.Nat.Base._*_ a) (powers a n)

  reflect : ∀ a b n → 1 ≤ n → (a Exp.^ n) ≤ (b Exp.^ n) → a ≤ b
  reflect a b (suc n) _ h = N.≮⇒≥ λ lt →
    N.<⇒≱ (N.^-monoˡ-< (suc n) lt) (E.subst₂ _≤_ (powers a (suc n)) (powers b (suc n)) h)

-- One explicit positive exponent suffices for tolerance 1/2.
sample-power : ℕ
sample-power = proj₁ (absorb 1 1 1)

module TwoLegs {c e} (K : CommutativeSemiring c e) where
  open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized)
  open import Arithmetic.WordPriceLower K V _≤_ N.≤-reflexive N.≤-trans N.≤-antisym N.+-mono-≤
    using (module Bound)
  open import Arithmetic.CopyRestriction K using (unit)
  open Ops K using (direct)

  module Test (P : Normalized 2) where
    open Normalized P
    private
      wire = λ m → unit m (1 ∷ 1 ∷ [])
      z : Zip _+_ (2 ∷ 2 ∷ []) (3 ∷ 3 ∷ []) (5 ∷ 5 ∷ [])
      z = leg {d = 2} {e = 3} (leg {d = 2} {e = 3} end)

    five : 5 ≤ price (direct z (wire 2) (wire 3))
    five = N.≤-trans (N.≤-reflexive (E.sym (E.cong₂ _+_
      (shared 2 (1 ∷ 1 ∷ []) E.refl) (shared 3 (1 ∷ 1 ∷ []) E.refl))))
      (Bound.superadditive P (leg end) (wire 2) (wire 3) E.refl counts reflect)

    zero-left : 3 ≤ price (direct (leg (leg end)) (wire 0) (wire 3))
    zero-left = N.≤-trans (N.≤-reflexive (E.sym (E.cong₂ _+_
      (shared 0 (1 ∷ 1 ∷ []) E.refl) (shared 3 (1 ∷ 1 ∷ []) E.refl))))
      (Bound.superadditive P (leg end) (wire 0) (wire 3) E.refl counts reflect)
