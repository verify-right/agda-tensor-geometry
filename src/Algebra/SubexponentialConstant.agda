{-# OPTIONS --safe --without-K #-}
-- Positive constants are subexponential: for c ≥ 1 and k ≥ 1, c·kⁿ ≤ (k+1)ⁿ for all n ≥ k·c.
-- Proof: Bernoulli's inequality k·(k+1)ᵐ ≥ k^(m+1) + m·kᵐ gives (k+1)ᵏ ≥ 2·kᵏ, hence
-- (k+1)^(k·j) ≥ 2ʲ·k^(k·j) ≥ j·k^(k·j); take j = c.
-- A constant is the subexponential factor of a catalytic comparison with a fixed catalyst
-- (Algebra.AsymptoticCatalytic); subexponential sequences: Strassen 1988, §2.
module Algebra.SubexponentialConstant where

open import Algebra.SubexponentialSequence using (Subexp)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties as ℕ
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open +-*-Solver using (solve; _:=_; _:*_; _:+_; con; _:^_)

-- k·(k+1)ᵐ ≥ k^(m+1) + m·kᵐ
bernoulli : ∀ k m → k ^ suc m + m * k ^ m ≤ k * suc k ^ m
bernoulli k zero = ≤-reflexive (solve 1 (λ k → k :* con 1 :+ con 0 :* con 1 := k :* con 1) refl k)
bernoulli k (suc m) = ≤-trans (≤-trans (m≤m+n lhs (m * k ^ m)) (≤-reflexive e₁))
  (≤-trans (*-monoʳ-≤ (suc k) ih) (≤-reflexive (solve 2 (λ k b → (con 1 :+ k) :* (k :* b) := k :* ((con 1 :+ k) :* b)) refl k (suc k ^ m))))
  where
  ih = bernoulli k m
  lhs = k ^ suc (suc m) + suc m * k ^ suc m
  e₁ : lhs + m * k ^ m ≡ suc k * (k ^ suc m + m * k ^ m)
  e₁ = alg k (k ^ m) m
    where
    alg : ∀ k p m → k * (k * p) + (1 + m) * (k * p) + m * p ≡ (1 + k) * (k * p + m * p)
    alg = solve 3 (λ k p m → k :* (k :* p) :+ (con 1 :+ m) :* (k :* p) :+ m :* p := (con 1 :+ k) :* (k :* p :+ m :* p)) refl

-- (k+1)ᵏ ≥ 2·kᵏ
two-bound : ∀ k → 1 ≤ k → 2 * k ^ k ≤ suc k ^ k
two-bound k k≥1 = *-cancelˡ-≤ k {{ℕ.>-nonZero k≥1}}
  (≤-trans (≤-reflexive (solve 2 (λ k p → k :* (con 2 :* p) := k :* p :+ k :* p) refl k (k ^ k))) (bernoulli k k))

-- (k+1)^(k·j) ≥ 2ʲ·k^(k·j)
double-block : ∀ k → 1 ≤ k → ∀ j → 2 ^ j * k ^ (k * j) ≤ suc k ^ (k * j)
double-block k k≥1 zero = subst (λ e → 1 * k ^ e ≤ suc k ^ e) (sym (*-zeroʳ k)) (≤-refl {1})
double-block k k≥1 (suc j) = subst (λ e → 2 ^ suc j * k ^ e ≤ suc k ^ e) (sym (*-suc k j))
  (subst₂ _≤_ (sym lhs) (sym (^-distribˡ-+-* (suc k) k (k * j)))
    (*-mono-≤ (two-bound k k≥1) (double-block k k≥1 j)))
  where
  lhs : 2 ^ suc j * k ^ (k + k * j) ≡ 2 * k ^ k * (2 ^ j * k ^ (k * j))
  lhs = trans (cong (2 ^ suc j *_) (^-distribˡ-+-* k k (k * j)))
              (solve 3 (λ a b c → con 2 :* a :* (b :* c) := con 2 :* b :* (a :* c)) refl (2 ^ j) (k ^ k) (k ^ (k * j)))

c≤2^c : ∀ c → c ≤ 2 ^ c
c≤2^c zero = ℕ.z≤n
c≤2^c (suc c) = ≤-trans (+-mono-≤ (m^n>0 2 c) (c≤2^c c)) (≤-reflexive (cong (2 ^ c +_) (sym (+-identityʳ (2 ^ c)))))

-- c·kⁿ ≤ (k+1)ⁿ once n ≥ k·c
const-upper : ∀ c k → 1 ≤ k → ∀ n → k * c ≤ n → c * k ^ n ≤ suc k ^ n
const-upper c k k≥1 n kc≤n with m≤n⇒∃[o]m+o≡n kc≤n
... | t , refl = subst₂ _≤_ (sym lhs) (sym (^-distribˡ-+-* (suc k) (k * c) t))
  (*-mono-≤ (≤-trans (*-monoˡ-≤ (k ^ (k * c)) (c≤2^c c)) (double-block k k≥1 c)) (^-monoˡ-≤ t (n≤1+n k)))
  where
  lhs : c * k ^ (k * c + t) ≡ c * k ^ (k * c) * k ^ t
  lhs = trans (cong (c *_) (^-distribˡ-+-* k (k * c) t)) (sym (*-assoc c _ _))

-- Every positive constant is subexponential.
subexp-const : ∀ c → 1 ≤ c → Subexp (λ _ → c)
subexp-const c c≥1 k k≥1 = k * c , λ n kc≤n →
  const-upper c k k≥1 n kc≤n ,
  ≤-trans (≤-trans (≤-reflexive (sym (*-identityˡ _)))
                   (*-monoˡ-≤ (k ^ n) c≥1))
          (*-monoʳ-≤ c (^-monoˡ-≤ n (n≤1+n k)))
