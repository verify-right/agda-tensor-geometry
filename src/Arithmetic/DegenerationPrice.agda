{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- Monotonicity under leading polynomial degenerations uses no sum law.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.DegenerationPrice {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where

open import Data.Nat.Base as N using ()
open import Data.List.Base using (length; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Tensor.Finite K using (Tensor)
import Tensor.Finite as TF
import Tensor.Coefficients as Coeff
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized)
open import Arithmetic.LinearOverhead +-commutativeMonoid _≤_ ref chain mono using (Archimedean)
open import Arithmetic.NormalizedRestriction K V _≤_ ref chain anti mono using (module Compare)
import Arithmetic.MapDegeneration as D

module Monotone (P : CommutativeSemiring c e) (L : Coeff.Laws K P)
  (let open Coeff.Laws L)
  (one : CommutativeSemiring._≈_ P (C (CommutativeSemiring.1# K)) (CommutativeSemiring.1# P))
  (mul : ∀ a b → CommutativeSemiring._≈_ P (C (CommutativeSemiring._*_ K a b))
    (CommutativeSemiring._*_ P (C a) (C b)))
  {arity} (F : Normalized arity) (arch : Archimedean)
  (reflect : ∀ a b n → 1 N.≤ n → (a ^ n) ≤ (b ^ n) → a ≤ b) where
  open Normalized F
  open Coeff.Leading K P L using (Lead)

  degeneration : ∀ {d e ds es h} (T : Tensor (d ∷ ds)) (U : Tensor (e ∷ es))
    (A : TF.Maps P (e ∷ es) (d ∷ ds)) →
    length (d ∷ ds) E.≡ arity → length (e ∷ es) E.≡ arity →
    (∀ x → Lead h (TF.act P A (λ i → C (T i)) x) (U x)) → price U ≤ price T
  degeneration {ds = ds} {h = h} T U A ht hu lead =
    Compare.polynomial F arch reflect T U ht hu (length ds) h
      (D.Powers.restrict K P L one mul A T U lead)
