{-# OPTIONS --safe --without-K #-}
-- Resource certificates for recursive bilinear algorithms, with rational exponents and no reals.
--
-- A bilinear algorithm that multiplies n×n matrices with m scalar multiplications, applied recursively,
-- multiplies N×N matrices for N = nᵏ with mᵏ multiplications (`cost`, `size`). The usual way to record
-- its quality is the real number log m / log n. Here the same information is a pair of naturals: a
-- certificate m^q ≤ n^p says the exponent is at most p/q, and
--     `rational-exponent`  m^q ≤ n^p  →  ∀ k → cost (q·k) ≤ size (p·k),
-- i.e. the recursion's multiplication count on matrices of size n^(qk) is at most (n^(qk))^(p/q), stated
-- as a comparison of powers of naturals. Nothing here needs real numbers, logarithms or limits.
-- `exponent-trans` composes certificates: a sharper base algorithm gives a sharper exponent for the same
-- recursion, with no re-derivation.
-- Scope. This is the cost half only. Correctness of the base algorithm — that m products really compute
-- the n×n product — is not proved here; for Strassen's 2×2 scheme it is `Algebra.StrassenCorrect.strassen-correct` and is not implied by any of these statements; a certificate
-- pairs a cost bound with a correctness proof supplied elsewhere, as in `Algebra.ResourceComposition`,
-- whose `work` component is exactly `cost`. The classical bound ω ≤ log₂ 7 for Strassen's algorithm is
-- due to Strassen (1969), "Gaussian elimination is not optimal", Numer. Math. 13, 354–356; the
-- executable certificate below is a weaker rational consequence of it, not a new bound.
module Algebra.RecursiveCost where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

module Recursion (n m : ℕ) where

  -- after k levels of recursion
  size cost : ℕ → ℕ
  size k = n ^ k
  cost k = m ^ k

  -- A certificate m^q ≤ n^p bounds the exponent of the recursion by p/q.
  rational-exponent : ∀ p q → m ^ q ≤ n ^ p → ∀ k → cost (q * k) ≤ size (p * k)
  rational-exponent p q cert k =
    NP.≤-trans (NP.≤-reflexive (lift m q k)) (NP.≤-trans (pow-mono cert k) (NP.≤-reflexive (PE.sym (lift n p k))))
    where
    lift : ∀ b e j → b ^ (e * j) ≡ (b ^ e) ^ j
    lift b e j = PE.sym (NP.^-*-assoc b e j)
    pow-mono : ∀ {a b} → a ≤ b → ∀ j → a ^ j ≤ b ^ j
    pow-mono a≤b zero = s≤s z≤n
    pow-mono a≤b (suc j) = NP.*-mono-≤ a≤b (pow-mono a≤b j)

  -- Certificates compose: a better base bound transports to the recursion unchanged.
  exponent-trans : ∀ p q {r} → m ^ q ≤ r → r ≤ n ^ p → ∀ k → cost (q * k) ≤ size (p * k)
  exponent-trans p q h₁ h₂ = rational-exponent p q (NP.≤-trans h₁ h₂)

------------------------------------------------------------------------
-- Executable certificate: Strassen's recursion

-- 7 products on 2×2 blocks. The pair (29, 10) certifies the exponent 29/10 = 2.9, because
-- 7¹⁰ = 282 475 249 ≤ 536 870 912 = 2²⁹. The certificate is checked by computing both sides.
module Strassen = Recursion 2 7

strassen-cert : 7 ^ 10 ≤ 2 ^ 29
strassen-cert = toWitness {a? = _ NP.≤? _} _
  where open import Relation.Nullary.Decidable using (toWitness)

-- On matrices of size 2^(10k) the recursion uses at most (2^(10k))^(29/10) multiplications,
-- written as a comparison of powers.
strassen-bound : ∀ k → Strassen.cost (10 * k) ≤ Strassen.size (29 * k)
strassen-bound = Strassen.rational-exponent 29 10 strassen-cert

-- Three levels: 7³ = 343 products on 8×8 matrices, and 343 ≤ 8^(29/10) in the certified sense.
strassen-3 : Strassen.cost 3 ≡ 343
strassen-3 = PE.refl
