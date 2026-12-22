{-# OPTIONS --safe --without-K #-}
-- An unplaced price that obeys the wire law at both readings is degenerate.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (wire law) and Theorem 7.8,
-- https://hexagonmath.org/pdf/2612.04265v1#page=34 .
--
-- The tensor pairₐ q on shape (q·q, q·q, 1, 1, 1) is the radial wire₁ at alphabet L = q·q up to the
-- symmetry of the identity matrix.  Centre first it is a spoke of length 1, `price ≤ unit L`
-- (`SquareRadialPrice`); centre last it is the diagonal a–a′ of length 2, `2 · unit L ≤ price`
-- (`SquarePlacedWire`).  A price that cannot distinguish the two placements then has
-- unit L + unit L ≤ unit L, and cancellation gives unit L ≤ ε: the wire value 4 · unit is bottom.
-- `SquarePlacedValue` removes the obstruction by naming the placement.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquareUnplacedDegenerate {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  {r ℓ} (R : CommutativeRing r ℓ)
  (one≉zero : let open CommutativeRing R using (1#; 0#) renaming (_≈_ to _≈ᴿ_)
              in ¬ (1# ≈ᴿ 0#))
  where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Matrix.Base (CommutativeRing.semiring R) using (I)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Tensor; _≈ᵗ_)
open import Arithmetic.SquareDiagonalPairs (CommutativeRing.commutativeSemiring R) using (pairₐ)
import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero as Radial

private
  module K = CommutativeRing R

  I-sym : ∀ {m} (i j : Fin m) → I i j K.≈ I j i
  I-sym zero zero = K.refl
  I-sym zero (suc j) = K.refl
  I-sym (suc i) zero = K.refl
  I-sym (suc i) (suc j) = I-sym i j

-- pairₐ q is the first radial wire at the alphabet q · q.
pair-wire : ∀ q → pairₐ q ≈ᵗ Radial.At.wire₁ (q * q)
pair-wire q (x , x′ , _ , _ , _ , tt) = I-sym x x′

module Prices
  (price : ∀ {ds} → Tensor ds → Carrier)
  (respect : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → price S ≤ price T)
  (unit : ℕ → Carrier)
  (spoke : ∀ L → price (Radial.At.wire₁ L) ≤ unit L)
  (pair : ∀ q → (2 × unit (q * q)) ≤ price (pairₐ q))
  (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b)
  where

  -- unit (q · q) + unit (q · q) ≤ unit (q · q), so unit (q · q) ≤ ε.
  degenerate : ∀ q → unit (q * q) ≤ ε
  degenerate q = cancel {unit (q * q)} {ε} {unit (q * q)}
    (≤-trans (≤-reflexive (∙-congˡ (sym (identityʳ (unit (q * q))))))
    (≤-trans (pair q)
    (≤-trans (respect (pair-wire q))
    (≤-trans (spoke (q * q)) (≤-reflexive (sym (identityˡ (unit (q * q)))))))))
