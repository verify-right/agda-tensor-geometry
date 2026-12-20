{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.SquareFilterExponent` (Eto, Theorem 7.8, proof).
--
-- n = 2, h = 2, v₁ = 2, v₂ = 1, g = 1: g + v₁ = 3 = h + v₂.  The node power is (2−2) + 2 + (2−1) + 1 = 4 = 2n and
-- the ε-exponent is 2·2·2 + (12 − 4 − 4) + 1 = 13 = 3n² + (g − h)².
-- `exhaustive` checks (I), (II) and the bound P ≤ 4n on all 3⁴ = 81 tuples with h, v₁, v₂, g ≤ 2.
-- `unfiltered` and `truncated` show that neither hypothesis of (II) can be dropped.
-- `filter-keeps` and `filter-removes` apply the Vandermonde filter over ℚ at the nodes 0, …, 4 (n = 1, row 2);
-- the `-computed` variants evaluate the same sums by normalization.
module Arithmetic.SquareFilterExponentExample where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; ∣_-_∣; _≡ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (_≤?_)
open import Data.Bool.Base using (true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; upTo; all)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareFilterExponent

------------------------------------------------------------------------
-- One diagonal, n = 2.

power-example : filter-power 2 2 2 1 1 ≡ 4
power-example = refl

exponent-example : diagonal-exponent 2 2 2 1 1 ≡ 13
exponent-example = refl

-- The same values obtained from the theorems.
power-from-I : filter-power 2 2 2 1 1 ≡ 2 * 2
power-from-I = filter-centre⇐ 2 2 2 1 1 (from-yes (2 ≤? 2)) (from-yes (1 ≤? 2)) refl

exponent-from-II : diagonal-exponent 2 2 2 1 1 ≡ 3 * 2 * 2 + ∣ 1 - 2 ∣ * ∣ 1 - 2 ∣
exponent-from-II = diagonal-exponent-square 2 2 2 1 1 (a′-exponent-natural 2 2 1 (from-yes (2 ≤? 2)) (from-yes (1 ≤? 2))) refl

-- Exhaustive check for n = 2: whenever the filter keeps a term, (II) holds, and the node power is at most 4n.
exhaustive : all (λ h → all (λ v₁ → all (λ v₂ → all (λ g →
    (filter-power 2 h v₁ v₂ g ≤ᵇ 8) ∧
    (if filter-power 2 h v₁ v₂ g ≡ᵇ 4
       then (g + v₁ ≡ᵇ h + v₂) ∧ (diagonal-exponent 2 h v₁ v₂ g ≡ᵇ 12 + ∣ g - h ∣ * ∣ g - h ∣)
       else not (g + v₁ ≡ᵇ h + v₂))) (upTo 3)) (upTo 3)) (upTo 3)) (upTo 3) ≡ true
exhaustive = refl

------------------------------------------------------------------------
-- The hypotheses of (II) are needed.

-- Without g + v₁ = h + v₂ (n = 1, h = 1, v₁ = v₂ = g = 0): the exponent is 2, not 3 + 1 = 4.
unfiltered : diagonal-exponent 1 1 0 0 0 ≡ 2
unfiltered = refl

unfiltered-power : filter-power 1 1 0 0 0 ≡ 1
unfiltered-power = refl

-- Without h² + 2hv₂ ≤ 3n² (n = 0, h = g = 1, v₁ = v₂ = 0): truncated subtraction gives 1, not 0 + 0 = 0.
truncated : diagonal-exponent 0 1 0 0 1 ≡ 1
truncated = refl

------------------------------------------------------------------------
-- Both diagonals, n = 1.

-- Off-diagonal term g = 0, h = 1, v₁ = 1, v₂ = 0 on the first diagonal: E = 6 + 1 + 0.
off-diagonal : square-exponent 1 1 1 0 0 0 0 0 0 ≡ 7
off-diagonal = refl

-- The diagonal term reaches the cutoff 6n², and only it does.
diagonal-term : square-exponent 1 1 0 0 1 0 1 1 0 ≡ 6
diagonal-term = refl

diagonal-forced : (1 ≡ 1 × 0 ≡ 0) × (0 ≡ 0 × 1 ≡ 1)
diagonal-forced = cutoff-attained {n = 1} {h = 1} {v₁ = 0} {v₂ = 0} {g = 1} {k = 0} {u₁ = 1} {u₂ = 1} {g′ = 0}
  (a′-exponent-natural 1 1 0 (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)))
  (a′-exponent-natural 1 0 1 (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1))) refl refl refl

------------------------------------------------------------------------
-- The filter over ℚ at the nodes 0, 1, 2, 3, 4 (n = 1).

open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _/_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-nil; sep-cons)

nodes : List ℚ
nodes = + 0 / 1 ∷ + 1 / 1 ∷ + 2 / 1 ∷ + 3 / 1 ∷ + 4 / 1 ∷ []

-- The node differences are 1, …, 4, with inverses 1/(k+1).
private
  inv : ℕ → ℚ
  inv k = + 1 / suc k

sep : Sep nodes
sep = sep-cons ((inv 0 , refl) ∷ (inv 1 , refl) ∷ (inv 2 , refl) ∷ (inv 3 , refl) ∷ [])
     (sep-cons ((inv 0 , refl) ∷ (inv 1 , refl) ∷ (inv 2 , refl) ∷ [])
     (sep-cons ((inv 0 , refl) ∷ (inv 1 , refl) ∷ [])
     (sep-cons ((inv 0 , refl) ∷ [])
     (sep-cons [] sep-nil))))

centre : Fin 5
centre = suc (suc zero)

open Filter.At +-*-commutativeRing nodes sep 1 centre refl (from-yes (5 ≤? 5)) using (filtered-sum; survives; vanishes)

-- h = 1, v₁ = 0, v₂ = 0, g = 1: g + v₁ = h + v₂, so the filtered sum is 1.
filter-keeps : filtered-sum 1 0 0 1 ≡ 1ℚ
filter-keeps = survives (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1)) refl

-- h = 1, v₁ = 0, v₂ = 0, g = 0: the filter removes the term.
filter-removes : filtered-sum 1 0 0 0 ≡ 0ℚ
filter-removes = vanishes (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (λ ())

-- The same sums evaluated by normalization.
filter-keeps-computed : filtered-sum 1 0 0 1 ≡ 1ℚ
filter-keeps-computed = refl

filter-removes-computed : filtered-sum 1 0 0 0 ≡ 0ℚ
filter-removes-computed = refl
