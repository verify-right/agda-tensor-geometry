{-# OPTIONS --safe --without-K #-}
-- Block-length argument (for `Regrouping∼`) for powers of one tensor under an admissible functional.
--
-- Problem.  Rate statements bound F(S^{⊗c}) by (y+ε)^c.  A bound is usually known for
-- one block length L only: F(S^{⊗L}) ≤ X.  For c = q·L + r with r ≤ L the power S^{⊗c}
-- splits into q blocks and a remainder.  Submultiplicativity (`F-++`, which needs a
-- `Regrouping∼`) bounds the blocks by X^q.  The remainder uses only `mul`, `unit-F` and
-- `bdd`: F(S^{⊗r}) ≤ bound^r, which is at most the constant (1 + bound)^L independent
-- of c.  This is the "write c = qL + r" step of Fekete-type arguments.
--
-- Results, with Pw c = F (prod (replicate c S)):
--  * `remainder-bound`  Pw r ≤ bound ^ r                       (no regrouping needed);
--  * `block-bound`      Pw (q * L + r) ≤ Pw L ^ q * Pw r;
--  * `rate-bound`       Pw L ≤ X, r ≤ L  ⇒  Pw (q * L + r) ≤ X ^ q * (1 + bound) ^ L.
-- Values are in ℕ, so (y+ε)^L is replaced by the block bound X; no real numbers occur.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleRateBound2 (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; F-++; prod)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; *-mono-≤; +-assoc; ^-monoˡ-≤; ^-monoʳ-≤;  *-assoc; *-identityˡ; n≤1+n)
open import Data.List.Base using (replicate; length; _++_; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; refl)

module _ (Rg : Regrouping∼) (S : Pow 1) where

  Pw : ℕ → ℕ
  Pw c = F (prod Rg (replicate c S))

  Pw-cong : ∀ {c d} → c ≡ d → Pw c ≡ Pw d
  Pw-cong = cong Pw

  remainder-bound : ∀ r → Pw r ≤ bound ^ r
  remainder-bound zero    = unit-F
  remainder-bound (suc r) =
    ≤-trans (mul S (prod Rg (replicate r S)))
            (*-mono-≤ (bdd S) (remainder-bound r))

  replicate-+ : ∀ m n (x : Pow 1) → replicate (m + n) x ≡ replicate m x ++ replicate n x
  replicate-+ zero    n x = refl
  replicate-+ (suc m) n x = cong (x ∷_) (replicate-+ m n x)

  Pw-+ : ∀ m n → Pw (m + n) ≤ Pw m * Pw n
  Pw-+ m n = ≤-trans (≤-reflexive (cong (λ l → F (prod Rg l)) (replicate-+ m n S)))
                     (F-++ Rg (replicate m S) (replicate n S))

  block-bound : ∀ L q r → Pw (q * L + r) ≤ Pw L ^ q * Pw r
  block-bound L zero    r = ≤-reflexive (sym (*-identityˡ (Pw r)))
  block-bound L (suc q) r =
    ≤-trans (≤-reflexive (Pw-cong (+-assoc L (q * L) r)))
    (≤-trans (Pw-+ L (q * L + r))
    (≤-trans (*-mono-≤ (≤-refl {Pw L}) (block-bound L q r))
             (≤-reflexive (sym (*-assoc (Pw L) (Pw L ^ q) (Pw r))))))

  -- (1 + bound)^L dominates the remainder.
  remainder-const : ∀ {L r} → r ≤ L → Pw r ≤ suc bound ^ L
  remainder-const {L} {r} r≤L =
    ≤-trans (remainder-bound r)
    (≤-trans (^-monoˡ-≤ r (n≤1+n bound))
             (^-monoʳ-≤ (suc bound) r≤L))

  rate-bound : ∀ {L X} → Pw L ≤ X → ∀ q {r} → r ≤ L → Pw (q * L + r) ≤ X ^ q * suc bound ^ L
  rate-bound {L} {X} h q r≤L =
    ≤-trans (block-bound L q _)
            (*-mono-≤ (^-monoˡ-≤ q h) (remainder-const r≤L))
