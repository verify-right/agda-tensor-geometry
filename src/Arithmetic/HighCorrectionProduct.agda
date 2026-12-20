{-# OPTIONS --safe --without-K #-}
-- Divisibility of a list product by a power of two, given one
-- divisibility witness per factor, and transport to any smaller
-- exponent.
--
-- If 2^eᵢ divides xᵢ for every factor in a list, then 2^(Σeᵢ) divides
-- the product Πxᵢ: this is the single-step ring fact `∣-*` (a·c ∣ b·d
-- from a∣b and c∣d), applied once per factor and telescoped along
-- `^-+` (p^(m+n) ≈ p^m·p^n), with the empty list as the base case,
-- where Σeᵢ = 0, Πxᵢ = 1 and 2^0 = 1 divides 1 by `∣-refl`. A divisor
-- of Πxᵢ at the full exponent Σeᵢ also divides it at any smaller
-- exponent k ≤ Σeᵢ, by `∣-trans` through 2^k ∣ 2^(Σeᵢ) (`^-∣`).
--
-- Factors and exponents are paired in a single `List (ℤ × ℕ)` rather
-- than two separate lists, so there is no side condition of equal
-- length to state or maintain.
--
-- Source: `Matrix.DivisibilityBudget` (`∣-*`, `∣-trans`, `^-∣`, `^-+`),
-- reused unchanged from the pinned revision used elsewhere in this
-- queue:
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/DivisibilityBudget.agda
-- and `∣-refl` ("any element divides itself") reused from
-- `Arithmetic.EvenRadixError`, already integrated in this library.
-- Context (not a port of a numbered theorem, only supporting
-- arithmetic): "Arithmetic tensor geometry",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.HighCorrectionProduct where

open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Nat.ListAction using (sum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import Matrix.DivisibilityBudget +-*-commutativeRing public
  using (_∣_; ∣-*; ∣-trans; ^-∣; ^-+; _^_)
open import Arithmetic.EvenRadixError using (∣-refl)

-- The radix-two unit, as an integer.

two : ℤ
two = + 2

------------------------------------------------------------------------
-- List product over the integers, with the ring unit for the empty
-- list; `Data.List.Base.product` is specialised to ℕ, so this is its
-- integer counterpart.

product : List ℤ → ℤ
product = foldr _*_ (+ 1)

------------------------------------------------------------------------
-- A list of (factor, exponent) pairs, with the total exponent and the
-- total product read off by `map`/`sum`/`product`.

exponents : List (ℤ × ℕ) → List ℕ
exponents = map proj₂

factors : List (ℤ × ℕ) → List ℤ
factors = map proj₁

total-exponent : List (ℤ × ℕ) → ℕ
total-exponent xes = sum (exponents xes)

total-product : List (ℤ × ℕ) → ℤ
total-product xes = product (factors xes)

-- Per-factor divisibility by the matching power of two.

Divides2^ : ℤ × ℕ → Set
Divides2^ (x , e) = two ^ e ∣ x

------------------------------------------------------------------------
-- Combine one divisibility witness per factor: 2^(Σeᵢ) divides Πxᵢ.
-- The empty list is the base case 2^0 ∣ 1; each cons step telescopes
-- `∣-*` along `^-+`.

high-correction-product-∣ : (xes : List (ℤ × ℕ)) →
  All Divides2^ xes → two ^ total-exponent xes ∣ total-product xes
high-correction-product-∣ [] [] = ∣-refl (+ 1)
high-correction-product-∣ ((x , e) ∷ xes) (h ∷ hs) =
  subst (λ d → d ∣ (x * total-product xes))
        (sym (^-+ two e (total-exponent xes)))
        (∣-* h (high-correction-product-∣ xes hs))

-- The same divisibility at any exponent k no larger than the total:
-- 2^k divides 2^(Σeᵢ), which divides Πxᵢ.

high-correction-product-≤∣ : (xes : List (ℤ × ℕ)) (k : ℕ) →
  k ≤ total-exponent xes → All Divides2^ xes →
  two ^ k ∣ total-product xes
high-correction-product-≤∣ xes k k≤Σe hs =
  ∣-trans (^-∣ two k≤Σe) (high-correction-product-∣ xes hs)
