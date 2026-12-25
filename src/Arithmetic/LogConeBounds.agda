{-# OPTIONS --safe --without-K #-}
-- Natural-number estimates behind the integer separation lemma of the log-cone order.
--   * `bracket`: every x ≥ 1 lies in [2^k, 2^(k+1)] for some k (the bit length k = ⌊log₂ x⌋);
--   * `bern`: Bernoulli's inequality in the form w^N (w+N) ≤ w (w+1)^N;
--   * `key`: if w < u and w·2^B < w+N then w^N·2^B < u^N;
--   * `Pr-below`, `Pr-above`: with k_p = ⌊log₂ p^N⌋,  2^{Σ k_p a_p} ≤ (∏ p^{a_p})^N ≤ 2^{Σ k_p a_p + Σ a_p}.
module Arithmetic.LogConeBounds where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality
open import Arithmetic.PrimeProduct using (Sm; Pr)

------------------------------------------------------------------------
-- Bit length

Bracket : ℕ → Set
Bracket x = ∃ λ k → 2 ^ k ≤ suc x × suc x ≤ 2 ^ suc k

private
  bracket-step : ∀ x k → 2 ^ k ≤ suc x → suc x ≤ 2 ^ suc k → Dec (suc (suc x) ≤ 2 ^ suc k) → Bracket (suc x)
  bracket-step x k lo hi (yes h) = k , ≤-trans lo (n≤1+n _) , h
  bracket-step x k lo hi (no ¬h) = suc k , ≤-trans (≤-reflexive e) (n≤1+n _) , ≤-trans (s≤s (m≤n+m (suc x) x)) (≤-reflexive (trans (double (suc x)) (trans (cong (2 *_) (sym e)) (sym (^-distribˡ-+-* 2 1 (suc k))))))
    where
    e : 2 ^ suc k ≡ suc x
    e = ≤-antisym (≤-pred (≰⇒> ¬h)) hi
    double : ∀ y → y + y ≡ 2 * y
    double = solve-∀

bracket : ∀ x → Bracket x
bracket zero = 0 , ≤-refl , s≤s z≤n
bracket (suc x) with bracket x
... | k , lo , hi = bracket-step x k lo hi (suc (suc x) ≤? 2 ^ suc k)

-- k_p = ⌊log₂ p^N⌋
kf : ℕ → ℕ → ℕ
kf N p = proj₁ (bracket (pred (p ^ N)))

kf-spec : ∀ N p → 1 ≤ p → 2 ^ kf N p ≤ p ^ N × p ^ N ≤ 2 ^ suc (kf N p)
kf-spec N p 1≤p = subst (λ x → 2 ^ kf N p ≤ x × x ≤ 2 ^ suc (kf N p)) (suc[pred[n]]≡n ne) (proj₂ (bracket (pred (p ^ N))))
  where
  ne : p ^ N ≢ 0
  ne = ≢-nonZero⁻¹ (p ^ N) {{m^n≢0 p N}}
    where instance _ = >-nonZero 1≤p

------------------------------------------------------------------------
-- Bernoulli and the key inequality

bern : ∀ w N → w ^ N * (w + N) ≤ w * suc w ^ N
bern w zero = ≤-reflexive (trans (*-identityˡ (w + 0)) (trans (+-identityʳ w) (sym (*-identityʳ w))))
bern w (suc N) = ≤-trans (≤-trans (m≤m+n lhs (A * N)) (≤-reflexive eq)) (≤-trans (*-monoʳ-≤ (suc w) (bern w N)) (≤-reflexive eq′))
  where
  A = w ^ N
  lhs = w * A * (w + suc N)
  eq : lhs + A * N ≡ suc w * (A * (w + N))
  eq = solve-eq A w N
    where solve-eq : ∀ A w N → w * A * (w + suc N) + A * N ≡ suc w * (A * (w + N))
          solve-eq = solve-∀
  eq′ : suc w * (w * suc w ^ N) ≡ w * (suc w * suc w ^ N)
  eq′ = solve-eq′ (suc w ^ N) w
    where solve-eq′ : ∀ B w → suc w * (w * B) ≡ w * (suc w * B)
          solve-eq′ = solve-∀

key : ∀ u w N B → 1 ≤ w → w < u → w * 2 ^ B < w + N → w ^ N * 2 ^ B < u ^ N
key u w N B 1≤w w<u h = *-cancelˡ-< w _ _ (<-≤-trans lt (≤-trans (bern w N) (*-monoʳ-≤ w (^-monoˡ-≤ N w<u))))
  where
  instance _ = >-nonZero 1≤w
  instance _ = m^n≢0 w N
  lt : w * (w ^ N * 2 ^ B) < w ^ N * (w + N)
  lt = subst (_< w ^ N * (w + N)) (shuffle w (w ^ N) (2 ^ B)) (*-monoʳ-< (w ^ N) h)
    where shuffle : ∀ w A T → A * (w * T) ≡ w * (A * T)
          shuffle = solve-∀

------------------------------------------------------------------------
-- Bounds on products

private
  mulpow : ∀ P p a N → (P * p ^ a) ^ N ≡ P ^ N * (p ^ N) ^ a
  mulpow P p a N = trans (^-distribʳ-* N P (p ^ a))
    (cong (P ^ N *_) (trans (^-*-assoc p a N) (trans (cong (p ^_) (*-comm a N)) (sym (^-*-assoc p N a)))))

-- K N i a = Σ_{p ∈ [2,i+1]} k_p a_p
K : ℕ → ℕ → (ℕ → ℕ) → ℕ
K N i a = Sm i (λ p → kf N p * a p)

Pr-below : ∀ N i a → 2 ^ K N i a ≤ Pr i a ^ N
Pr-below N zero a = ≤-reflexive (sym (^-zeroˡ N))
Pr-below N (suc i) a = ≤-trans (≤-reflexive (^-distribˡ-+-* 2 (K N i a) (kf N p * a p)))
  (≤-trans (*-mono-≤ (Pr-below N i a) (≤-trans (≤-reflexive (sym (^-*-assoc 2 (kf N p) (a p)))) (^-monoˡ-≤ (a p) (proj₁ (kf-spec N p (s≤s z≤n))))))
           (≤-reflexive (sym (mulpow (Pr i a) p (a p) N))))
  where p = 2 + i

Pr-above : ∀ N i a → Pr i a ^ N ≤ 2 ^ (K N i a + Sm i a)
Pr-above N zero a = ≤-reflexive (^-zeroˡ N)
Pr-above N (suc i) a = ≤-trans (≤-reflexive (mulpow (Pr i a) p (a p) N))
  (≤-trans (*-mono-≤ (Pr-above N i a) (^-monoˡ-≤ (a p) (proj₂ (kf-spec N p (s≤s z≤n)))))
    (≤-reflexive (trans (cong (2 ^ (K N i a + Sm i a) *_) (^-*-assoc 2 (suc (kf N p)) (a p)))
      (trans (sym (^-distribˡ-+-* 2 (K N i a + Sm i a) (suc (kf N p) * a p)))
             (cong (2 ^_) (exp-eq (K N i a) (kf N p) (a p) (Sm i a)))))))
  where
  p = 2 + i
  exp-eq : ∀ K k a S → K + S + suc k * a ≡ K + k * a + (S + a)
  exp-eq = solve-∀
