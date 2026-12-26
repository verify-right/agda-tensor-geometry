{-# OPTIONS --safe --without-K #-}
-- The weight on integer vectors of length b, standing for ℤ[X]/(Xᵇ − p),
-- as a multiplicative valuation. Packages the facts of RamifiedWeight,
-- RamifiedSum and RamifiedProduct, and derives that the product has no
-- zero divisors. Source: OpenAI, Simultaneous adelic comparison and
-- arithmetic tensor geometry (see RamifiedNodeDistance for the link).
-- Not formalized here: the ring laws of `product` and its isomorphism with
-- ℤ[X]/(Xᵇ − p); the interface speaks only about the explicit operations.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedValuation (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

open import Data.Integer.Base using (ℤ; 0ℤ)
open import Data.List.Base using (List; map)
open import Data.Fin.Base using (Fin)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; replicate; zipWith)
open import Data.Integer.Base using (_-_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Data.Nat.Properties as N
open import NumberTheory.Valuation q using (p)
open import NumberTheory.IntegerValuation q using (ℕ∞; _⊓∞_; _+∞_; _≤∞_; v∞)
open import Arithmetic.RamifiedWeight q prime k
open import Arithmetic.RamifiedSum q prime k
open import Arithmetic.RamifiedProduct q prime k
open import Arithmetic.RamifiedNodes q prime k using (Digits)
open import Arithmetic.RamifiedNodeDistance q prime k

-- A valuation on a type with zero, addition and multiplication.
record Valuation (R : Set) (zero : R) (_⊕_ _⊗_ : R → R → R) : Set where
  field
    val : R → ℕ∞
    val-zero : val zero ≡ nothing
    zero-val : ∀ x → val x ≡ nothing → x ≡ zero
    ultra : ∀ x y → (val x ⊓∞ val y) ≤∞ val (x ⊕ y)
    multiplicative : ∀ x y → val (x ⊗ y) ≡ val x +∞ val y

-- Weight on ℤ[X]/(Xᵇ − p) in units where X = π has weight 1 (πᵇ = p).
ramified : Valuation (Vec ℤ b) (replicate b 0ℤ) _⊞_ product
ramified = record
  { val = weight
  ; val-zero = zero-weight b
  ; zero-val = weight-zero
  ; ultra = ultrametric
  ; multiplicative = λ x y → product-weight x y N.≤-refl
  }

-- A valuation with infinite value only at zero makes the product
-- free of zero divisors.
no-zero-divisors : ∀ (x y : Vec ℤ b) → product x y ≡ replicate b 0ℤ →
  x ≡ replicate b 0ℤ ⊎ y ≡ replicate b 0ℤ
no-zero-divisors x y h = split x y (weight x) (weight y) refl refl
  (trans (sym (product-weight x y N.≤-refl)) (trans (cong weight h) (zero-weight b)))
  where
  split : ∀ x y wx wy → weight x ≡ wx → weight y ≡ wy → wx +∞ wy ≡ nothing →
    x ≡ replicate b 0ℤ ⊎ y ≡ replicate b 0ℤ
  split x y nothing wy ex ey _ = inj₁ (weight-zero x ex)
  split x y (just m) nothing ex ey _ = inj₂ (weight-zero y ey)
  split x y (just m) (just n) ex ey ()

-- Node law: for equal-length digit strings the weight of t(l) − t(m) is
-- 1 + vₚ(l − m), where l, m are the integers with those base-p digits.
node-law : ∀ (ds : Digits) →
  weight (zipWith _-_ (node (map proj₁ ds)) (node (map proj₂ ds))) ≡
  up (v∞ (integer (map proj₁ ds) - integer (map proj₂ ds)))
node-law = node-distance
