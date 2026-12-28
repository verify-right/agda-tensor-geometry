{-# OPTIONS --safe --without-K #-}
-- Block-length argument for powers of one tensor under an admissible functional.
--
-- Problem.  Rate statements bound F(S^{⊗c}) by (y+ε)^c.  A bound is usually known for
-- one block length L only: F(S^{⊗L}) ≤ X.  For c = q·L + r with r ≤ L the power S^{⊗c}
-- splits into q blocks and a remainder.  Submultiplicativity (`F-++`, which needs a
-- `Regrouping`) bounds the blocks by X^q.  The remainder uses only `mul`, `unit-F` and
-- `bdd`: F(S^{⊗r}) ≤ bound^r, which is at most the constant (1 + bound)^L independent
-- of c.  This is the "write c = qL + r" step of Fekete-type arguments.
--
-- Results, with Pw c = F (prod (replicate c S)):
--  * `remainder-bound`  Pw r ≤ bound ^ r                       (no regrouping needed);
--  * `block-bound`      Pw (q * L + r) ≤ Pw L ^ q * Pw r;
--  * `rate-bound`       Pw L ≤ X, r ≤ L  ⇒  Pw (q * L + r) ≤ X ^ q * (1 + bound) ^ L.
-- The proofs are those of `Tensor.AdmissibleRateBound2` for ∼ = ≈ (`toRegrouping∼`).
-- Values are in ℕ, so (y+ε)^L is replaced by the block bound X; no real numbers occur.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleRateBound (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping A using (Regrouping; toRegrouping∼; prod)
import Tensor.AdmissibleRateBound2 A as B
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_)
open import Data.List.Base using (replicate; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module _ (Rg : Regrouping) (S : Pow 1) where
  private R = toRegrouping∼ Rg

  Pw : ℕ → ℕ
  Pw c = F (prod Rg (replicate c S))

  Pw-cong : ∀ {c d} → c ≡ d → Pw c ≡ Pw d
  Pw-cong = B.Pw-cong R S

  remainder-bound : ∀ r → Pw r ≤ bound ^ r
  remainder-bound = B.remainder-bound R S

  replicate-+ : ∀ m n (x : Pow 1) → replicate (m + n) x ≡ replicate m x ++ replicate n x
  replicate-+ = B.replicate-+ R S

  Pw-+ : ∀ m n → Pw (m + n) ≤ Pw m * Pw n
  Pw-+ = B.Pw-+ R S

  block-bound : ∀ L q r → Pw (q * L + r) ≤ Pw L ^ q * Pw r
  block-bound = B.block-bound R S

  -- (1 + bound)^L dominates the remainder.
  remainder-const : ∀ {L r} → r ≤ L → Pw r ≤ suc bound ^ L
  remainder-const = B.remainder-const R S

  rate-bound : ∀ {L X} → Pw L ≤ X → ∀ q {r} → r ≤ L → Pw (q * L + r) ≤ X ^ q * suc bound ^ L
  rate-bound = B.rate-bound R S
