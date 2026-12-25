{-# OPTIONS --safe --without-K #-}
-- Behrend's construction with growing dimension: cleared bound |B|^k ≥ N^(k−1).
--
-- Take dimension s = 4j + u + 4 (so s ≥ 4k for k = j + 1), digits below H = 2^(s−1), base 2H = 2^s.
-- `Combinatorics.BehrendSupply` gives a progression-free set L ⊆ [0, N), N = (2^s)^s = 2^(s²), with
--   H^s ≤ M · |L|,   M = 1 + s(H − 1)²  (number of squared norms).
-- Since M ≤ s·H² ≤ 2^(3s), raising to the power k gives N^(k−1) · M^k ≤ 2^(s²(k−1) + 3sk) ≤ 2^((s−1)sk)
-- = (H^s)^k ≤ M^k · |L|^k, and M^k cancels: N^(k−1) ≤ |L|^k  (`behrend-cleared`).
-- The exponent inequality is s²(k−1) + 3sk + s(s − 4k) = (s−1)sk, which needs s ≥ 4k.
-- Source: Behrend, PNAS 32 (1946), doi:10.1073/pnas.32.12.331. The exact-constant form (natural
-- numbers, no logarithms or real exponents) is a constructive reformulation of the standard estimate.
module Combinatorics.BehrendCleared where

open import Data.Nat.Base using (ℕ; zero; suc; pred; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; NonZero)
open import Data.Nat.Properties
open import Data.List.Base using (List; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import Combinatorics.BehrendSupply as BS

private
  n≤2^n : ∀ n → n ≤ 2 ^ n
  n≤2^n zero    = z≤n
  n≤2^n (suc n) = ≤-trans (s≤s (n≤2^n n))
    (≤-trans (+-monoˡ-≤ (2 ^ n) (m^n>0 2 n)) (≤-reflexive (cong (2 ^ n +_) (sym (+-identityʳ (2 ^ n))))))

  -- M ≤ s·H² for s ≥ 1, with M = 1 + s(H−1)².
  expand : ∀ s h → s * (suc h * suc h) ≡ s * (h * h) + (s + 2 * (s * h))
  expand = solve-∀

  M≤ : ∀ t h → suc (suc t * (h * h)) ≤ suc t * (suc h * suc h)
  M≤ t h = ≤-trans (≤-reflexive (+-comm 1 X))
             (≤-trans (+-monoʳ-≤ X (≤-trans (s≤s z≤n) (m≤m+n (suc t) (2 * (suc t * h)))))
                      (≤-reflexive (sym (expand (suc t) h))))
    where X = suc t * (h * h)

  -- exponent bookkeeping: (s−1)·s·k = s²(k−1) + 3sk + s·u  for s = 4k + u
  exps : ∀ j u → let t = 4 * j + u + 3 in
    suc t * suc t * j + 3 * suc t * suc j + suc t * u ≡ t * suc t * suc j
  exps = solve-∀

  pow-mono : ∀ {a b} → a ≤ b → 2 ^ a ≤ 2 ^ b
  pow-mono = ^-monoʳ-≤ 2

-- Progression-free list (same shape as `Arithmetic.TriangleSupport.ProgressionFree (_∈ L)`).
APFree : List ℕ → Set
APFree L = ∀ {a b c} → a ∈ L → b ∈ L → c ∈ L → a + b ≡ 2 * c → a ≡ c × b ≡ c

-- Cleared Behrend bound, for s = 4j + u + 4 and k = j + 1.
-- The ambient size is N = 2^(s²); |L|^(j+1) ≥ N^j, and L ⊆ [0, N) is progression-free.
behrend-cleared : ∀ j u → Σ (List ℕ) λ L → Unique L × APFree L ×
  (∀ {a} → a ∈ L → a < 2 ^ (suc (4 * j + u + 3) * suc (4 * j + u + 3))) ×
  (2 ^ (suc (4 * j + u + 3) * suc (4 * j + u + 3))) ^ j ≤ length L ^ suc j
behrend-cleared j u = Sup.set , Sup.unique , Sup.apfree , bnd , final
  where
  t s k : ℕ
  t = 4 * j + u + 3
  s = suc t
  k = suc j
  instance nz2t : NonZero (2 ^ t)
  nz2t = m^n≢0 2 t
  h : ℕ
  h = pred (2 ^ t)
  e : suc h ≡ 2 ^ t
  e = suc-pred (2 ^ t)
  module BH = BS h
  module Sup = BH.Supply (BH.supply s)
  M ℓ : ℕ
  M = suc (s * (h * h))
  ℓ = length Sup.set
  B≡ : 2 * suc h ≡ 2 ^ s
  B≡ = cong (2 *_) e
  N≡ : (2 * suc h) ^ s ≡ 2 ^ (s * s)
  N≡ = trans (cong (_^ s) B≡) (^-*-assoc 2 s s)
  bnd : ∀ {a} → a ∈ Sup.set → a < 2 ^ (s * s)
  bnd {a} m = subst (λ N → a < N) N≡ (Sup.bound m)
  -- H^s ≤ M·ℓ
  step1 : (2 ^ t) ^ s ≤ M * ℓ
  step1 = subst (_≤ M * ℓ) (cong (_^ s) e) Sup.large
  step2 : ((2 ^ t) ^ s) ^ k ≤ M ^ k * ℓ ^ k
  step2 = subst (((2 ^ t) ^ s) ^ k ≤_) (^-distribʳ-* k M ℓ) (^-monoˡ-≤ k step1)
  hpow : ((2 ^ t) ^ s) ^ k ≡ 2 ^ (t * s * k)
  hpow = trans (cong (_^ k) (^-*-assoc 2 t s)) (^-*-assoc 2 (t * s) k)
  -- M ≤ 2^(3s)
  M≤3s : M ≤ 2 ^ (3 * s)
  M≤3s = ≤-trans (M≤ t h)
           (≤-trans (≤-reflexive (cong (λ H → s * (H * H)) e))
             (≤-trans (*-monoˡ-≤ (2 ^ t * 2 ^ t) (n≤2^n s))
               (≤-trans (≤-reflexive (sym (trans (^-distribˡ-+-* 2 s (t + t)) (cong (2 ^ s *_) (^-distribˡ-+-* 2 t t)))))
                        (pow-mono (≤-trans (+-monoʳ-≤ s (+-mono-≤ (n≤1+n t) (n≤1+n t)))
                                           (≤-reflexive (solve-∀′ s)))))))
    where solve-∀′ : ∀ s → s + (s + s) ≡ 3 * s
          solve-∀′ = solve-∀
  Mk : M ^ k ≤ 2 ^ (3 * s * k)
  Mk = subst (M ^ k ≤_) (^-*-assoc 2 (3 * s) k) (^-monoˡ-≤ k M≤3s)
  step5 : ((2 ^ (s * s)) ^ j) * M ^ k ≤ ((2 ^ t) ^ s) ^ k
  step5 = ≤-trans (*-monoʳ-≤ ((2 ^ (s * s)) ^ j) Mk)
            (≤-trans (≤-reflexive (trans (cong (_* 2 ^ (3 * s * k)) (^-*-assoc 2 (s * s) j))
                                    (sym (^-distribˡ-+-* 2 (s * s * j) (3 * s * k)))))
              (≤-trans (pow-mono (≤-trans (m≤m+n (s * s * j + 3 * s * k) (s * u)) (≤-reflexive (exps j u))))
                       (≤-reflexive (sym hpow))))
  final : (2 ^ (s * s)) ^ j ≤ ℓ ^ k
  final = *-cancelʳ-≤ ((2 ^ (s * s)) ^ j) (ℓ ^ k) (M ^ k) {{m^n≢0 M k}}
            (≤-trans step5 (subst (((2 ^ t) ^ s) ^ k ≤_) (*-comm (M ^ k) (ℓ ^ k)) step2))
