{-# OPTIONS --safe --without-K #-}
-- Distinct primes are admissible radicands of a radical tower.
--
-- Arithmetic.RadicalTowerOrder builds ℚ[√p₁]…[√pₖ] from a list ps with
-- `Good ps`: no nonempty product of distinct entries of ps is a rational
-- square. For ps a list of pairwise distinct primes this holds, and the proof
-- is the squarefree criterion of Arithmetic.RadicalIndep:
--
-- * a product of distinct primes is squarefree (`sqfree-prime-mul`: if q is
--   prime, q ∤ m and m is squarefree, then q m is squarefree; a square k²
--   dividing q m is coprime to q, hence divides m, or q ∣ k and then q ∣ m);
-- * a squarefree number other than 1 is not a rational square
--   (`Arithmetic.RadicalIndep.indep-ℚ`).
--
-- `good-primes : Distinct ps → All Prime ps → Good (map ℕ→ℚ ps)`.
-- Reference: Hardy and Wright, An Introduction to the Theory of Numbers,
-- Section 12.4 (squarefree integers) and Section 4.2 (irrationality of √m).
module Arithmetic.PrimeRadicands where

open import Arithmetic.PrimePowerDivisibility using (coprime-*)
open import Arithmetic.RadicalIndep using (indep-ℚ; sqfree-1)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-*)
open import Arithmetic.RadicalTowerOrder using (Good; Indep; Pos)
open import Arithmetic.Squarefree using (SqFree)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_; NonZero)
open import Data.Nat.Coprimality using (Coprime)
import Data.Nat.Coprimality as Cop
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; ∣-trans; ∣1⇒≡1; *-cancelˡ-∣; n∣m*n; m∣m*n)
import Data.Nat.Properties as ℕ
import Data.Nat.Tactic.RingSolver as NS
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒irreducible; ¬prime[0]; ¬prime[1])
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; ¬_)

-- Pairwise distinct entries.
Distinct : List ℕ → Set
Distinct []       = ⊤
Distinct (q ∷ ps) = All (λ r → q ≢ r) ps × Distinct ps

prime≢0 : ∀ {q} → Prime q → q ≢ 0
prime≢0 pq q0 = ¬prime[0] (subst Prime q0 pq)

prime≢1 : ∀ {q} → Prime q → q ≢ 1
prime≢1 pq q1 = ¬prime[1] (subst Prime q1 pq)

-- A prime divisor of a prime is that prime.
prime∣prime : ∀ {p q} → Prime p → Prime q → p ∣ q → p ≡ q
prime∣prime pp pq p∣q with prime⇒irreducible pq p∣q
... | inj₁ p1 = ⊥-elim (prime≢1 pp p1)
... | inj₂ pq′ = pq′

-- A prime not dividing k is coprime to k.
prime-coprime : ∀ {q k} → Prime q → ¬ q ∣ k → Coprime q k
prime-coprime pq q∤k (d∣q , d∣k) with prime⇒irreducible pq d∣q
... | inj₁ d1 = d1
... | inj₂ d≡q = ⊥-elim (q∤k (subst (_∣ _) d≡q d∣k))

-- q prime, q ∤ m, m squarefree: q m is squarefree.
sqfree-prime-mul : ∀ {q m} → Prime q → SqFree m → ¬ q ∣ m → SqFree (q * m)
sqfree-prime-mul {q} {m} pq sf q∤m k k²∣qm with q ∣? k
... | no q∤k = sf k (Cop.coprime-divisor (coprime-* c c) k²∣qm)
  where c : Coprime k q
        c = Cop.sym (prime-coprime pq q∤k)
... | yes (divides j k≡jq) = ⊥-elim (q∤m (∣-trans (n∣m*n (j * j)) j²q∣m))
  where
  instance _ = ℕ.≢-nonZero (prime≢0 pq)
  e : k * k ≡ q * (j * j * q)
  e = trans (cong (λ z → z * z) k≡jq) (lem j q)
    where lem : ∀ j q → j * q * (j * q) ≡ q * (j * j * q)
          lem = NS.solve-∀
  j²q∣m : j * j * q ∣ m
  j²q∣m = *-cancelˡ-∣ q (subst (_∣ q * m) e k²∣qm)

-- A prime is squarefree.
sqfree-prime : ∀ {q} → Prime q → SqFree q
sqfree-prime {q} pq = subst SqFree (ℕ.*-identityʳ q) (sqfree-prime-mul pq sqfree-1 q∤1)
  where q∤1 : ¬ q ∣ 1
        q∤1 q∣1 = prime≢1 pq (∣1⇒≡1 q∣1)

private
  q*m≢0 : ∀ {q m} → q ≢ 0 → m ≢ 0 → q * m ≢ 0
  q*m≢0 {q} q0 m0 e with ℕ.m*n≡0⇒m≡0∨n≡0 q e
  ... | inj₁ x = q0 x
  ... | inj₂ y = m0 y

-- Independence of ℕ→ℚ m over ps: every e = m·∏I stays squarefree.
indep-primes : ∀ ps m → Distinct ps → All Prime ps → All (λ q → ¬ q ∣ m) ps →
  SqFree m → m ≢ 0 → m ≢ 1 → Indep (map ℕ→ℚ ps) (ℕ→ℚ m)
indep-primes [] m _ _ _ sf m0 m1 = indep-ℚ sf m0 m1
indep-primes (q ∷ ps) m (dq , dps) (pq ∷ pps) (q∤m ∷ ps∤m) sf m0 m1 =
  indep-primes ps m dps pps ps∤m sf m0 m1 ,
  subst (Indep (map ℕ→ℚ ps)) (ℕ→ℚ-* q m) (indep-primes ps (q * m) dps pps (ps∤qm pps dq ps∤m) (sqfree-prime-mul pq sf q∤m) (q*m≢0 (prime≢0 pq) m0) qm≢1)
  where
  ps∤qm : ∀ {rs} → All Prime rs → All (λ r → q ≢ r) rs → All (λ r → ¬ r ∣ m) rs → All (λ r → ¬ r ∣ q * m) rs
  ps∤qm [] [] [] = []
  ps∤qm (pr ∷ prs) (q≢r ∷ qrs) (r∤m ∷ rms) = (λ r∣qm → helper pr q≢r r∤m r∣qm) ∷ ps∤qm prs qrs rms
    where helper : ∀ {r} → Prime r → q ≢ r → ¬ r ∣ m → ¬ r ∣ q * m
          helper pr q≢r r∤m r∣qm with euclidsLemma q m pr r∣qm
          ... | inj₁ r∣q = q≢r (sym (prime∣prime pr pq r∣q))
          ... | inj₂ r∣m = r∤m r∣m
  qm≢1 : q * m ≢ 1
  qm≢1 e = prime≢1 pq (ℕ.m*n≡1⇒m≡1 q m e)

ℕ→ℚ-nonneg : ∀ n → 0ℚ ≤ ℕ→ℚ n
ℕ→ℚ-nonneg zero = Q.≤-refl
ℕ→ℚ-nonneg (suc n) = Q.≤-trans (Q.nonNegative⁻¹ 1ℚ {{_}}) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 1ℚ))) (Q.+-mono-≤ Q.≤-refl (ℕ→ℚ-nonneg n)))

-- ℕ→ℚ n is a positive radicand for n ≠ 0.
ℕ→ℚ-pos : ∀ {n} → n ≢ 0 → Pos (ℕ→ℚ n)
ℕ→ℚ-pos {zero} n0 = ⊥-elim (n0 refl)
ℕ→ℚ-pos {suc n} _ = ℕ→ℚ-nonneg (suc n) , λ e → Q.<-irrefl refl (subst (λ z → 0ℚ < z) (sym e) (pos n))
  where
  pos : ∀ n → 0ℚ < ℕ→ℚ (suc n)
  pos n = Q.<-≤-trans (Q.positive⁻¹ 1ℚ {{_}}) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 1ℚ))) (Q.+-mono-≤ Q.≤-refl (ℕ→ℚ-nonneg n)))

good-primes : ∀ ps → Distinct ps → All Prime ps → Good (map ℕ→ℚ ps)
good-primes [] _ _ = tt
good-primes (q ∷ ps) (dq , dps) (pq ∷ pps) =
  good-primes ps dps pps , ℕ→ℚ-pos (prime≢0 pq) ,
  indep-primes ps q dps pps (∤q pps dq) (sqfree-prime pq) (prime≢0 pq) (prime≢1 pq)
  where
  ∤q : ∀ {rs} → All Prime rs → All (λ r → q ≢ r) rs → All (λ r → ¬ r ∣ q) rs
  ∤q [] [] = []
  ∤q (pr ∷ prs) (q≢r ∷ qrs) = (λ r∣q → q≢r (sym (prime∣prime pr pq r∣q))) ∷ ∤q prs qrs
