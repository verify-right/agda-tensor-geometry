{-# OPTIONS --safe --without-K #-}
-- Subexponential sequences are stable under division of the index: if h is subexponential and
-- d ≥ 1, then n ↦ h(⌊n/d⌋) is subexponential.  Write n = r + d·q with r < d.  Applying the
-- hypothesis at K = kᵈ and using K + 1 ≤ (k+1)ᵈ gives
--   h(q)·kⁿ = kʳ·h(q)·Kᑫ ≤ kʳ·(K+1)ᑫ ≤ (k+1)ⁿ  and  kⁿ = kʳ·Kᑫ ≤ h(q)·(k+1)ⁿ.
-- Used for the asymptotic root rule (Algebra.AsymptoticRoot); sequences: Strassen 1988, §2.
module Algebra.SubexponentialQuotient where

open import Algebra.SubexponentialSequence using (Subexp)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; s≤s; z≤n; NonZero)
open import Data.Nat.Properties as ℕ
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n; m*n/n≡m; /-monoˡ-≤)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open +-*-Solver using (solve; _:=_; _:*_; _:+_; con)

-- kᵈ + 1 ≤ (k+1)ᵈ for d ≥ 1
pow-step : ∀ k d → 1 ≤ d → suc (k ^ d) ≤ suc k ^ d
pow-step k (suc zero) _ = subst₂ _≤_ (cong suc (sym (^-identityʳ k))) (sym (^-identityʳ (suc k))) ≤-refl
pow-step k (suc (suc d)) _ = ≤-trans step (*-monoʳ-≤ (suc k) (pow-step k (suc d) (s≤s z≤n)))
  where
  x = k ^ suc d
  step : suc (k * x) ≤ suc k * suc x
  step = ≤-trans (s≤s (m≤m+n (k * x) (k + x)))
    (≤-reflexive (solve 2 (λ k x → con 1 :+ (k :* x :+ (k :+ x)) := (con 1 :+ k) :* (con 1 :+ x)) refl k x))

-- n = r + d·q gives kⁿ = kʳ·(kᵈ)ᑫ
module _ (k d q r : ℕ) where
  split : ∀ n → n ≡ r + d * q → k ^ n ≡ k ^ r * (k ^ d) ^ q
  split n e = trans (cong (k ^_) e) (trans (^-distribˡ-+-* k r (d * q)) (cong (k ^ r *_) (sym (^-*-assoc k d q))))

pos-pow : ∀ k → 1 ≤ k → ∀ n → 1 ≤ k ^ n
pos-pow k k≥1 n = m^n>0 k {{ℕ.>-nonZero k≥1}} n

subexp-quot : ∀ p {h} → Subexp h → Subexp (λ n → h (n / suc p))
subexp-quot p {h} sh k k≥1 with sh (k ^ suc p) (pos-pow k k≥1 (suc p))
... | Nq , H = Nq * suc p , λ n Nd≤n →
  let d = suc p
      q = n / d
      r = n % d
      e : n ≡ r + d * q
      e = trans (m≡m%n+[m/n]*n n d) (cong (r +_) (*-comm q d))
      Nq≤q : Nq ≤ q
      Nq≤q = subst (_≤ q) (m*n/n≡m Nq d) (/-monoˡ-≤ d Nd≤n)
      K = k ^ d
      hq = proj₁ (H q Nq≤q)
      lq = proj₂ (H q Nq≤q)
      kr≤ = ^-monoˡ-≤ r (n≤1+n k)
      Kq≤ : suc K ^ q ≤ (suc k ^ d) ^ q
      Kq≤ = ^-monoˡ-≤ q (pow-step k d (s≤s z≤n))
      sn : suc k ^ n ≡ suc k ^ r * (suc k ^ d) ^ q
      sn = split (suc k) d q r n e
      kn : k ^ n ≡ k ^ r * K ^ q
      kn = split k d q r n e
      swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
      swap = solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl
  in ≤-trans (≤-reflexive (trans (cong (h q *_) kn) (swap (h q) (k ^ r) (K ^ q))))
       (≤-trans (*-monoʳ-≤ (k ^ r) hq)
       (≤-trans (*-mono-≤ kr≤ Kq≤) (≤-reflexive (sym sn))))
   , ≤-trans (≤-reflexive kn)
       (≤-trans (*-monoʳ-≤ (k ^ r) lq)
       (≤-trans (≤-reflexive (swap (k ^ r) (h q) (suc K ^ q)))
       (≤-trans (*-monoʳ-≤ (h q) (*-mono-≤ kr≤ Kq≤)) (≤-reflexive (cong (h q *_) (sym sn))))))
