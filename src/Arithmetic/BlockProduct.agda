{-# OPTIONS --safe --without-K #-}
-- Block product bound (Lemma B of the C2 plan, fermionic-state-count-C2-reviewed.md §5), cleared.
--
-- Bernoulli-type inequality  c · (c + a(b+1))^b ≤ (c + ab)^(b+1),  that is
--   (1 + a/s)^b ≤ 1/(1 − ab/s)  with s = c + ab,
-- which is Π(1+u) ≤ 1/(1−Σu) for b equal factors.  Hence if r/p ≤ (s+a)/s and
-- 2ab ≤ s (so s ≤ 2c) then (r/p)^b ≤ 2.
module Arithmetic.BlockProduct where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst₂; subst)

private
  step-alg : ∀ a b c → c * (c + a * suc (suc b)) ≤ (c + a * suc b) * (c + a)
  step-alg a b c = ≤-trans (m≤m+n _ (a * a * suc b)) (≤-reflexive (sym (e a b c)))
    where e : ∀ a b c → (c + a * suc b) * (c + a) ≡ c * (c + a * suc (suc b)) + a * a * suc b
          e = solve-∀

-- c·(c + a(b+1))^b ≤ (c + ab)^(b+1)
bernoulli : ∀ a b c → c * (c + a * suc b) ^ b ≤ (c + a * b) ^ suc b
bernoulli a zero c =
  ≤-reflexive (trans (*-identityʳ c) (trans (sym (+-identityʳ c))
    (trans (cong (c +_) (sym (*-zeroʳ a))) (sym (*-identityʳ _)))))
bernoulli a (suc b) c = go u v (c + a) ihb (step-alg a b c)
  where
  u v : ℕ
  u = c + a * suc (suc b)
  v = c + a * suc b
  eu : c + a + a * suc b ≡ u
  eu = solve-∀′ a b c
    where solve-∀′ : ∀ a b c → c + a + a * suc b ≡ c + a * suc (suc b)
          solve-∀′ = solve-∀
  ev : c + a + a * b ≡ v
  ev = solve-∀″ a b c
    where solve-∀″ : ∀ a b c → c + a + a * b ≡ c + a * suc b
          solve-∀″ = solve-∀
  ihb : (c + a) * u ^ b ≤ v ^ suc b
  ihb = subst₂ (λ x y → (c + a) * x ^ b ≤ y ^ suc b) eu ev (bernoulli a b (c + a))
  go : ∀ u v ca → ca * u ^ b ≤ v ^ suc b → c * u ≤ v * ca → c * u ^ suc b ≤ v ^ suc (suc b)
  go u v ca ih st =
    ≤-trans (≤-reflexive (sym (*-assoc c u (u ^ b))))
      (≤-trans (*-monoˡ-≤ (u ^ b) st)
        (≤-trans (≤-reflexive (*-assoc v ca (u ^ b))) (*-monoʳ-≤ v ih)))

private
  core : ∀ a b c r p → 0 < c → a * b ≤ c → r * (c + a * b) ≤ p * (c + a * b + a) → r ^ b ≤ 2 * p ^ b
  core a b c r p 0<c ab≤c rs =
    *-cancelˡ-≤ c {{>-nonZero 0<c}} (*-cancelʳ-≤ _ _ (s ^ b) {{m^n≢0 s b {{>-nonZero 0<s}}}} chain)
    where
    s = c + a * b
    0<s : 0 < s
    0<s = <-≤-trans 0<c (m≤m+n c (a * b))
    s≤2c : s ≤ 2 * c
    s≤2c = ≤-trans (+-monoʳ-≤ c ab≤c) (≤-reflexive (sym (2*c c)))
      where 2*c : ∀ c → 2 * c ≡ c + c
            2*c = solve-∀
    pw : r ^ b * s ^ b ≤ p ^ b * (s + a) ^ b
    pw = subst₂ _≤_ (^-distribʳ-* b r s) (^-distribʳ-* b p (s + a)) (^-monoˡ-≤ b rs)
    bern : c * (s + a) ^ b ≤ s ^ suc b
    bern = subst₂ (λ x y → c * x ^ b ≤ y) (e1 a b c) refl (bernoulli a b c)
      where e1 : ∀ a b c → c + a * suc b ≡ c + a * b + a
            e1 = solve-∀
    chain : c * r ^ b * s ^ b ≤ c * (2 * p ^ b) * s ^ b
    chain =
      ≤-trans (≤-reflexive (e2 c (r ^ b) (s ^ b)))
        (≤-trans (*-monoʳ-≤ c pw)
          (≤-trans (≤-reflexive (e3 c (p ^ b) ((s + a) ^ b)))
            (≤-trans (*-monoʳ-≤ (p ^ b) bern)
              (≤-trans (≤-reflexive (e4 (p ^ b) s (s ^ b)))
                (≤-trans (*-monoˡ-≤ (s ^ b) (*-monoʳ-≤ (p ^ b) s≤2c))
                  (≤-reflexive (e5 c (p ^ b) (s ^ b))))))))
      where
      e2 : ∀ c x y → c * x * y ≡ c * (x * y)
      e2 = solve-∀
      e3 : ∀ c x y → c * (x * y) ≡ x * (c * y)
      e3 = solve-∀
      e4 : ∀ x s t → x * (s * t) ≡ x * s * t
      e4 = solve-∀
      e5 : ∀ c x y → x * (2 * c) * y ≡ c * (2 * x) * y
      e5 = solve-∀

-- If r·s ≤ p·(s+a), 0 < s and 2ab ≤ s then r^b ≤ 2·p^b.
ratio-block : ∀ a b s r p → 0 < s → r * s ≤ p * (s + a) → 2 * (a * b) ≤ s → r ^ b ≤ 2 * p ^ b
ratio-block a b s r p 0<s0 rs 2ab with m≤n⇒∃[o]m+o≡n (≤-trans (m≤m+n (a * b) (a * b)) (≤-trans (≤-reflexive (sym (e a b))) 2ab))
  where e : ∀ a b → 2 * (a * b) ≡ a * b + a * b
        e = solve-∀
... | c , refl = core a b c r p 0<c ab≤c (subst₂ _≤_ (cong (r *_) (+-comm (a * b) c)) (cong (λ z → p * (z + a)) (+-comm (a * b) c)) rs)
  where
  ab≤c : a * b ≤ c
  ab≤c = +-cancelˡ-≤ (a * b) (a * b) c (subst (λ z → a * b + a * b ≤ z) refl (≤-trans (≤-reflexive (sym (e a b))) 2ab))
    where e : ∀ a b → 2 * (a * b) ≡ a * b + a * b
          e = solve-∀
  0<c : 0 < c
  0<c = pos c ab≤c 0<s0
    where pos : ∀ c → a * b ≤ c → 0 < a * b + c → 0 < c
          pos zero    h p = ⊥-elim (<⇒≱ p (≤-trans (≤-reflexive (+-identityʳ _)) h))
          pos (suc c) h p = s≤s z≤n
