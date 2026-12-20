{-# OPTIONS --safe --without-K #-}
-- Crossing exponents of bigraded sectors and their behaviour under concatenation.
--
-- A sector is a pair (k, l) of natural degrees. For a list xs = (k₀,l₀), …, (k_{n−1},l_{n−1})
-- the crossing count is
--   c(xs) = Σ_{0 ≤ j < i < n} kᵢ · lⱼ                                        (`crossings`),
-- the later k-degree times the earlier l-degree, summed over strictly ordered positions.
-- It is the Koszul exponent of reordering a product Πᵢ (aᵢ ⊗ bᵢ) of homogeneous elements
-- with deg aᵢ = kᵢ, deg bᵢ = lᵢ into (Πᵢ aᵢ) ⊗ (Πᵢ bᵢ): moving a_i to the left past the
-- earlier b_j costs (−1)^(kᵢ lⱼ).
--
-- The definition recurses on the first sector: the head (k, l) is the earliest position, so
-- it pairs its l with the k of every later sector, c((k,l) ∷ xs) = l · sumK(xs) + c(xs).
-- `crossings-snoc` gives the dual recursion on the last sector. Together they fix the
-- convention j < i; for example c([(1,2),(3,4)]) = 3 · 2 = 6.
--
--   * `crossings-++`: c(xs ++ ys) = c(xs) + c(ys) + sumL(xs) · sumK(ys). The cross term
--     counts the pairs with the later position in ys and the earlier one in xs.
--   * `sign-++`: (−1)^c(xs ++ ys) = (−1)^c(xs) · (−1)^c(ys) · (−1)^(sumL(xs) · sumK(ys)),
--     from `crossings-++` and `Arithmetic.FermionPascal.alt-+`.
--
-- Source: openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Arithmetic tensor geometry
--   (December 11, 2026), Appendix B.1, proof of Lemma B.2 (The error at finite length): grouping
--   the columns of a degree sector on n + m colors by block, with degrees kᵢ on the first and
--   lᵢ on the second block at input i, gives the sign (−1)^(Σ_{i>j} kᵢ lⱼ). Here sector i is
--   (kᵢ, lᵢ) and that sign is `alt (crossings xs)`. `crossings-++` splits this exponent along a
--   division of the inputs into two consecutive groups; it is an elementary finite-sum identity.
--   https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.SectorCrossings where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.ListAction using (sum)
open import Data.Nat.ListAction.Properties using (sum-++)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.List.Base using (List; []; _∷_; _++_; [_]; map)
open import Data.List.Properties using (map-++)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Probability.FactorialInversion using (alt)
open import Arithmetic.FermionPascal using (alt-+)

-- A sector: a pair of natural degrees (k, l).
Sector : Set
Sector = ℕ × ℕ

sumK sumL : List Sector → ℕ
sumK xs = sum (map proj₁ xs)
sumL xs = sum (map proj₂ xs)

sumK-++ : ∀ xs ys → sumK (xs ++ ys) ≡ sumK xs + sumK ys
sumK-++ xs ys = trans (cong sum (map-++ proj₁ xs ys)) (sum-++ (map proj₁ xs) (map proj₁ ys))

sumL-++ : ∀ xs ys → sumL (xs ++ ys) ≡ sumL xs + sumL ys
sumL-++ xs ys = trans (cong sum (map-++ proj₂ xs ys)) (sum-++ (map proj₂ xs) (map proj₂ ys))

-- c(xs) = Σ_{j < i} kᵢ · lⱼ; the head is position 0.
crossings : List Sector → ℕ
crossings [] = 0
crossings ((k , l) ∷ xs) = l * sumK xs + crossings xs

private
  step : ∀ l a b x y s → l * (a + b) + (x + y + s * b) ≡ l * a + x + y + (l + s) * b
  step = solve-∀

crossings-++ : ∀ xs ys → crossings (xs ++ ys) ≡ crossings xs + crossings ys + sumL xs * sumK ys
crossings-++ [] ys = sym (NP.+-identityʳ (crossings ys))
crossings-++ ((k , l) ∷ xs) ys =
  trans (cong₂ (λ a x → l * a + x) (sumK-++ xs ys) (crossings-++ xs ys))
        (step l (sumK xs) (sumK ys) (crossings xs) (crossings ys) (sumL xs))

-- Recursion on the last sector: it pairs its k with the l of every earlier sector.
crossings-snoc : ∀ xs k l → crossings (xs ++ [ (k , l) ]) ≡ crossings xs + sumL xs * k
crossings-snoc xs k l =
  trans (crossings-++ xs [ (k , l) ])
        (cong₂ (λ a b → a + sumL xs * b) singleton (NP.+-identityʳ k))
  where
  -- c([x]) = l · 0 + 0 is not definitionally zero.
  singleton : crossings xs + crossings [ (k , l) ] ≡ crossings xs
  singleton = trans (cong (crossings xs +_) (trans (NP.+-identityʳ (l * 0)) (NP.*-zeroʳ l)))
                    (NP.+-identityʳ (crossings xs))

-- (−1)^c(xs ++ ys) splits into the two inner signs and the cross sign.
sign-++ : ∀ xs ys →
  alt (crossings (xs ++ ys)) ≡ alt (crossings xs) ℤ.* alt (crossings ys) ℤ.* alt (sumL xs * sumK ys)
sign-++ xs ys =
  trans (cong alt (crossings-++ xs ys))
        (trans (alt-+ (crossings xs + crossings ys) (sumL xs * sumK ys))
               (cong (ℤ._* alt (sumL xs * sumK ys)) (alt-+ (crossings xs) (crossings ys))))
