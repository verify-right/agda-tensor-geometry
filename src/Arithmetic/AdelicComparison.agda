{-# OPTIONS --safe --without-K #-}
-- Adelic comparison for integer matrices (ATG book, Theorem 13.3) at integer scale ℓ,
-- over a finite list of distinct primes, with denominators cleared and both sides squared.
--
-- Book form: ∑_p log (q / ∑ⱼ |dⱼ|_p^λ) ≤ λ log ‖T‖_F. Write e_{p,j} = v_p(dⱼ), pick
-- E_p ≥ e_{p,j}, and S_p = ∑ⱼ p^(ℓ(E_p − e_{p,j})), so ∑ⱼ |dⱼ|_p^ℓ = S_p / p^(ℓ E_p). Then
--   q / ∑ⱼ |dⱼ|_p^ℓ = q·p^(ℓE_p)/S_p,
-- and the theorem raised to the power 2q, restricted to the primes in qs, reads
--   (∏_p q^q·p^(ℓqE_p))² · q^(qℓ) ≤ (∏_p S_p^q)² · F^(qℓ)          (`comparison`)
-- with F = ‖T‖_F² the sum of squares of all entries.
--
-- Proof as in the book: `Algebra.LocalMean.local-mean` at each prime, the product formula
-- in the form ∏_p p^(v_p d) = `budget`, and `Arithmetic.SmithAMGM` (Hadamard + AM–GM) for
-- q^q·b² ≤ F^q. The per-pivot exponents e are a parameter: the hypothesis `splits` asks that
-- they sum to v_p(d) for d = d₁⋯d_q at every prime p. A prime dividing no dⱼ has E_p = 0 and S_p = q, so its
-- factor is 1; taking qs to contain the prime divisors of d gives the full theorem.
module Arithmetic.AdelicComparison where

open import Data.Nat.Base as N using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat.Primality using (Prime)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Algebra.AMGM using (sum)
open import Algebra.LocalMean using (local-mean)
open import Arithmetic.PrimeBudget using (base; budget; Primes)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithPrimeBudget using (module For)
import Arithmetic.SmithAMGM as SmithAMGM
open import Algebra.SelectedSum using (Injective)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)

∏ : (ℕ → ℕ) → List ℕ → ℕ
∏ f [] = 1
∏ f (p ∷ ps) = f p * ∏ f ps

-- Product of the local inequalities over a list of primes (indexed as in `PrimeBudget`).
module Local (q ℓ : ℕ) (E : ℕ → ℕ) (e : ℕ → Fin q → ℕ) (bounded : ∀ p j → e p j ≤ E p) where

  L S : ℕ → ℕ
  L p = q ^ q * base p ^ (ℓ * (q * E p))
  S p = sum (λ j → base p ^ (ℓ * (E p ∸ e p j))) ^ q

  w : ℕ → ℕ
  w p = sum (e p)

  private
    pow-budget : ∀ ps → budget w ps ^ ℓ ≡ ∏ (λ p → base p ^ (ℓ * w p)) ps
    pow-budget [] = NP.^-zeroˡ ℓ
    pow-budget (p ∷ ps) = trans (NP.^-distribʳ-* ℓ (base p ^ w p) (budget w ps))
      (cong₂ _*_ (trans (NP.^-*-assoc (base p) (w p) ℓ) (cong (base p ^_) (NP.*-comm (w p) ℓ))) (pow-budget ps))

    swap4 : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
    swap4 a b c d = trans (NP.*-assoc a b (c * d)) (trans (cong (a *_) (trans (sym (NP.*-assoc b c d))
      (trans (cong (_* d) (NP.*-comm b c)) (NP.*-assoc c b d)))) (sym (NP.*-assoc a c (b * d))))

  local : ∀ ps → ∏ L ps ≤ ∏ S ps * budget w ps ^ ℓ
  local [] = NP.≤-reflexive (sym (trans (NP.+-identityʳ (1 ^ ℓ)) (NP.^-zeroˡ ℓ)))
  local (p ∷ ps) = subst (L p * ∏ L ps ≤_)
    (trans (swap4 (S p) (base p ^ (ℓ * w p)) (∏ S ps) _) (cong ((S p * ∏ S ps) *_) (sym (pow-budget (p ∷ ps)))))
    (NP.*-mono-≤ (local-mean (base p) ℓ (E p) (e p) (bounded p))
      (subst (∏ L ps ≤_) (cong (∏ S ps *_) (pow-budget ps)) (local ps)))

  -- Combine with a global bound q^q·b² ≤ F^q on b = budget w ps.
  comparison : ∀ ps F → q ^ q * (budget w ps * budget w ps) ≤ F ^ q →
    (∏ L ps * ∏ L ps) * q ^ (q * ℓ) ≤ (∏ S ps * ∏ S ps) * F ^ (q * ℓ)
  comparison ps F global = NP.≤-trans (NP.*-monoˡ-≤ (q ^ (q * ℓ)) (NP.*-mono-≤ (local ps) (local ps)))
    (subst₂ _≤_ (sym lhs) (sym rhs) (NP.*-monoʳ-≤ (∏ S ps * ∏ S ps) (NP.^-monoˡ-≤ ℓ global)))
    where
    b = budget w ps
    s = ∏ S ps
    lhs : (s * b ^ ℓ) * (s * b ^ ℓ) * q ^ (q * ℓ) ≡ (s * s) * (q ^ q * (b * b)) ^ ℓ
    lhs = trans (cong (_* q ^ (q * ℓ)) (swap4 s (b ^ ℓ) s (b ^ ℓ)))
      (trans (NP.*-assoc (s * s) _ _) (cong ((s * s) *_)
        (trans (cong (_* q ^ (q * ℓ)) (sym (NP.^-distribʳ-* ℓ b b)))
        (trans (NP.*-comm ((b * b) ^ ℓ) _)
        (trans (cong (_* (b * b) ^ ℓ) (sym (NP.^-*-assoc q q ℓ))) (sym (NP.^-distribʳ-* ℓ (q ^ q) (b * b))))))))
    rhs : (s * s) * F ^ (q * ℓ) ≡ (s * s) * (F ^ q) ^ ℓ
    rhs = cong ((s * s) *_) (sym (NP.^-*-assoc F q ℓ))

-- Instance for a Smith certificate: q = r pivots, F = sum of squares of all entries.
module Smith {m n} {A} (s : Result {m} {n} A) where
  open Certificate s using (r)
  open For s using (weight)

  private
    budget-cong : ∀ {f g} → (∀ p → Prime (base p) → f p ≡ g p) → ∀ {ps} → Primes ps → budget f ps ≡ budget g ps
    budget-cong eq [] = refl
    budget-cong eq {p ∷ ps} (pp ∷ pr) = cong₂ (λ x y → base p ^ x * y) (eq p pp) (budget-cong eq pr)

  module _ (i : Fin r → Fin m) (j : Fin r → Fin n) (inj-i : Injective i) (inj-j : Injective j)
    (ne : det (λ a b → A (i a) (j b)) ≢ + 0)
    (ℓ : ℕ) (E : ℕ → ℕ) (e : ℕ → Fin r → ℕ) (bounded : ∀ p k → e p k ≤ E p)
    (splits : ∀ p → Prime (base p) → sum (e p) ≡ weight p) where
    open Local r ℓ E e bounded public using (L; S)
    open SmithAMGM.Smith.Selected s i j inj-i inj-j using (T; prime-amgm)

    adelic-comparison : ∀ {ps} → Primes ps → Unique ps →
      (∏ L ps * ∏ L ps) * r ^ (r * ℓ) ≤ (∏ S ps * ∏ S ps) * T ^ (r * ℓ)
    adelic-comparison {ps} pr us = Local.comparison r ℓ E e bounded ps T
      (subst (λ b → r ^ r * (b * b) ≤ T ^ r) (sym (budget-cong splits pr)) (prime-amgm pr us ne))
