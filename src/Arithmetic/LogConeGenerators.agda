{-# OPTIONS --safe --without-K #-}
-- The separation inequality for one generator λ(n) − λ(m), n > m ≥ 1, in natural numbers.
--
-- Write a = (λ(n) − λ(m))⁺ and b = (λ(n) − λ(m))⁻ (pointwise truncated differences), so a + λ(m) = b + λ(n).
-- With u = ∏ p^{a_p} and w = ∏ p^{b_p} this gives u·m = w·n, hence w < u.  For N > n·m and k_p = ⌊log₂ p^N⌋,
-- Σ k_p b_p < Σ k_p a_p  (`gen-positive`).  Source of the argument: integer separation lemma of
-- the logarithm-cone order (reduced fractions n/m, Bernoulli bound on (u/w)^N); `Arithmetic.LogConeBounds`.
module Arithmetic.LogConeGenerators where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Arithmetic.PrimeExponent using (pv)
open import Arithmetic.PrimeProduct
open import Arithmetic.LogConeBounds

pos neg : ℕ → ℕ → ℕ → ℕ
pos n m p = pv p n ∸ pv p m
neg n m p = pv p m ∸ pv p n

monus-eq : ∀ x y → (x ∸ y) + y ≡ (y ∸ x) + x
monus-eq x y with ≤-total x y
... | inj₁ x≤y = trans (cong (_+ y) (m≤n⇒m∸n≡0 x≤y)) (sym (m∸n+n≡m x≤y))
... | inj₂ y≤x = trans (m∸n+n≡m y≤x) (cong (_+ x) (sym (m≤n⇒m∸n≡0 y≤x)))

-- u·m = w·n
product-eq : ∀ i n m → 1 ≤ m → m ≤ suc i → 1 ≤ n → n ≤ suc i →
  Pr i (pos n m) * m ≡ Pr i (neg n m) * n
product-eq i n m 1≤m m≤ 1≤n n≤ = begin
  Pr i (pos n m) * m                               ≡⟨ cong (Pr i (pos n m) *_) (sym (Pr-λ i m 1≤m m≤)) ⟩
  Pr i (pos n m) * Pr i (λ p → pv p m)             ≡⟨ sym (Pr-add i (pos n m) (λ p → pv p m)) ⟩
  Pr i (λ p → pos n m p + pv p m)                  ≡⟨ Pr-ext i (λ k _ → monus-eq (pv (2 + k) n) (pv (2 + k) m)) ⟩
  Pr i (λ p → neg n m p + pv p n)                  ≡⟨ Pr-add i (neg n m) (λ p → pv p n) ⟩
  Pr i (neg n m) * Pr i (λ p → pv p n)             ≡⟨ cong (Pr i (neg n m) *_) (Pr-λ i n 1≤n n≤) ⟩
  Pr i (neg n m) * n                               ∎
  where open ≡-Reasoning

gen-positive : ∀ N i n m → 1 ≤ m → m < n → n ≤ suc i → n * m < N →
  K N i (neg n m) < K N i (pos n m)
gen-positive N i n m 1≤m m<n n≤ nm<N = result (≤-<-connex (K N i a) (K N i b))
  where
  a b : ℕ → ℕ
  a = pos n m
  b = neg n m
  1≤n : 1 ≤ n
  1≤n = ≤-trans 1≤m (<⇒≤ m<n)
  m≤ : m ≤ suc i
  m≤ = ≤-trans (<⇒≤ m<n) n≤
  u w : ℕ
  u = Pr i a
  w = Pr i b
  1≤w : 1 ≤ w
  1≤w = Pr-pos i b
  eq : u * m ≡ w * n
  eq = product-eq i n m 1≤m m≤ 1≤n n≤
  w<u : w < u
  w<u with ≤-<-connex u w
  ... | inj₂ w<u = w<u
  ... | inj₁ u≤w = ⊥-elim (<-irrefl eq (≤-<-trans (*-monoˡ-≤ m u≤w) (*-monoʳ-< w {{>-nonZero 1≤w}} m<n)))
  u≤n : u ≤ n
  u≤n = ≤-trans (Pr-mono i (λ p → m∸n≤m (pv p n) (pv p m))) (≤-reflexive (Pr-λ i n 1≤n n≤))
  w≤m : w ≤ m
  w≤m = ≤-trans (Pr-mono i (λ p → m∸n≤m (pv p m) (pv p n))) (≤-reflexive (Pr-λ i m 1≤m m≤))
  S : ℕ
  S = Sm i a
  hyp : w * 2 ^ S < w + N
  hyp = ≤-<-trans (≤-trans (*-mono-≤ w≤m (≤-trans (Pr-exp i a) u≤n)) (≤-reflexive (*-comm m n)))
          (≤-trans nm<N (m≤n+m N w))
  strict : w ^ N * 2 ^ S < u ^ N
  strict = key u w N S 1≤w w<u hyp
  result : K N i a ≤ K N i b ⊎ K N i b < K N i a → K N i b < K N i a
  result (inj₂ lt) = lt
  result (inj₁ le) = ⊥-elim (<⇒≱ strict (≤-trans (Pr-above N i a)
    (≤-trans (≤-reflexive (^-distribˡ-+-* 2 (K N i a) S))
      (≤-trans (*-monoˡ-≤ (2 ^ S) (≤-trans (^-monoʳ-≤ 2 le) (Pr-below N i b))) ≤-refl))))
