{-# OPTIONS --safe --without-K #-}
-- Subexponential sequences f : ℕ → ℕ, i.e. f n ^ (1/n) → 1, stated without roots:
-- for every k ≥ 1, eventually  f n · kⁿ ≤ (k+1)ⁿ  and  kⁿ ≤ f n · (k+1)ⁿ.
-- (The real-number condition  k/(k+1) ≤ f(n)^(1/n) ≤ (k+1)/k  rewritten in ℕ.)
-- Closed under pointwise product: the window for k is the window for k′ = 2k+1, because
--   k (k′+1)² ≤ k′² (k+1).
-- Used for Strassen's asymptotic preorder (Strassen 1988, §2; Lean:
-- PaperLib/Algebra/Semiring/AsymptoticSpectrum.lean, IsSubexponentialSeq).
module Algebra.SubexponentialSequence where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _⊔_; NonZero)
open import Data.Nat.Properties as ℕ
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open +-*-Solver using (solve; _:=_; _:*_; _:+_; con; _:^_)

Subexp : (ℕ → ℕ) → Set
Subexp f = ∀ k → 1 ≤ k → ∃ λ N → ∀ n → N ≤ n →
  (f n * k ^ n ≤ suc k ^ n) × (k ^ n ≤ f n * suc k ^ n)

-- Constant sequence 1 is subexponential.
subexp-one : Subexp (λ _ → 1)
subexp-one k k≥1 = 0 , λ n _ →
  ≤-trans (≤-reflexive (+-identityʳ _)) (^-monoˡ-≤ n (n≤1+n k)) ,
  ≤-trans (^-monoˡ-≤ n (n≤1+n k)) (≤-reflexive (sym (+-identityʳ _)))

^-distrib-* : ∀ a b n → (a * b) ^ n ≡ a ^ n * b ^ n
^-distrib-* a b zero = refl
^-distrib-* a b (suc n) rewrite ^-distrib-* a b n =
  solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) refl a b (a ^ n) (b ^ n)

-- Abstract arithmetic: p = k′ⁿ, q = (k′+1)ⁿ, r = kⁿ, s = (k+1)ⁿ.
module _ (f g p q r s : ℕ) where
  upper : 1 ≤ p → f * p ≤ q → g * p ≤ q → r * q * q ≤ p * p * s → (f * g) * r ≤ s
  upper p≥1 hf hg hk = ℕ.*-cancelʳ-≤ ((f * g) * r) s (p * p) {{nz}} step
    where
    instance nz : NonZero (p * p)
    nz = ℕ.>-nonZero (ℕ.*-mono-≤ p≥1 p≥1)
    step : ((f * g) * r) * (p * p) ≤ s * (p * p)
    step = ≤-trans (≤-reflexive (solve 5 (λ f g r p _ → ((f :* g) :* r) :* (p :* p) := ((f :* p) :* (g :* p)) :* r) refl f g r p 0))
           (≤-trans (ℕ.*-monoˡ-≤ r (ℕ.*-mono-≤ hf hg))
           (≤-trans (≤-reflexive (solve 3 (λ q r _ → (q :* q) :* r := r :* q :* q) refl q r 0))
           (≤-trans hk (≤-reflexive (solve 3 (λ p s _ → p :* p :* s := s :* (p :* p)) refl p s 0)))))

  lower : 1 ≤ q → p ≤ f * q → p ≤ g * q → r * q * q ≤ p * p * s → r ≤ (f * g) * s
  lower q≥1 hf hg hk = ℕ.*-cancelʳ-≤ r ((f * g) * s) (q * q) {{nz}} step
    where
    instance nz : NonZero (q * q)
    nz = ℕ.>-nonZero (ℕ.*-mono-≤ q≥1 q≥1)
    step : r * (q * q) ≤ ((f * g) * s) * (q * q)
    step = ≤-trans (≤-reflexive (solve 3 (λ q r _ → r :* (q :* q) := r :* q :* q) refl q r 0))
           (≤-trans hk
           (≤-trans (ℕ.*-monoˡ-≤ s (ℕ.*-mono-≤ hf hg))
                    (≤-reflexive (solve 5 (λ f g q s _ → ((f :* q) :* (g :* q)) :* s := ((f :* g) :* s) :* (q :* q)) refl f g q s 0))))

-- k (k′+1)² ≤ k′² (k+1) for k′ = 2k+1
key : ∀ k → k * (suc (suc (2 * k)) * suc (suc (2 * k))) ≤ suc (2 * k) * suc (2 * k) * suc k
key k = subst (k * (suc (suc (2 * k)) * suc (suc (2 * k))) ≤_) (sym eq) (ℕ.m≤m+n _ (suc k))
  where
  eq : suc (2 * k) * suc (2 * k) * suc k ≡ k * (suc (suc (2 * k)) * suc (suc (2 * k))) + suc k
  eq = solve 1 (λ k → (con 1 :+ con 2 :* k) :* (con 1 :+ con 2 :* k) :* (con 1 :+ k) :=
                      k :* ((con 2 :+ con 2 :* k) :* (con 2 :+ con 2 :* k)) :+ (con 1 :+ k)) refl k

-- key to the n-th power, in the form r q q ≤ p p s
key-pow : ∀ k n → (k ^ n) * (suc (suc (2 * k)) ^ n) * (suc (suc (2 * k)) ^ n)
                ≤ (suc (2 * k) ^ n) * (suc (2 * k) ^ n) * (suc k ^ n)
key-pow k n = subst₂ _≤_ (lhs) (rhs) (^-monoˡ-≤ n (key k))
  where
  open import Relation.Binary.PropositionalEquality using (subst₂; trans)
  lhs : (k * (suc (suc (2 * k)) * suc (suc (2 * k)))) ^ n ≡ (k ^ n) * (suc (suc (2 * k)) ^ n) * (suc (suc (2 * k)) ^ n)
  lhs = trans (trans (^-distrib-* k _ n) (cong (k ^ n *_) (^-distrib-* (suc (suc (2 * k))) (suc (suc (2 * k))) n))) (sym (*-assoc (k ^ n) (suc (suc (2 * k)) ^ n) (suc (suc (2 * k)) ^ n)))
  rhs : (suc (2 * k) * suc (2 * k) * suc k) ^ n ≡ (suc (2 * k) ^ n) * (suc (2 * k) ^ n) * (suc k ^ n)
  rhs = trans (^-distrib-* _ _ n) (cong (_* suc k ^ n) (^-distrib-* _ _ n))

subexp-mul : ∀ {f g} → Subexp f → Subexp g → Subexp (λ n → f n * g n)
subexp-mul {f} {g} sf sg k k≥1 with sf (suc (2 * k)) (ℕ.s≤s ℕ.z≤n) | sg (suc (2 * k)) (ℕ.s≤s ℕ.z≤n)
... | Nf , hf | Ng , hg = (Nf ⊔ Ng) , λ n N≤n →
  let a = hf n (≤-trans (ℕ.m≤m⊔n Nf Ng) N≤n)
      b = hg n (≤-trans (ℕ.m≤n⊔m Nf Ng) N≤n)
      p≥1 = ℕ.m^n>0 (suc (2 * k)) n
      q≥1 = ℕ.m^n>0 (suc (suc (2 * k))) n
  in upper (f n) (g n) _ _ _ _ p≥1 (proj₁ a) (proj₁ b) (key-pow k n)
   , lower (f n) (g n) _ _ _ _ q≥1 (proj₂ a) (proj₂ b) (key-pow k n)
