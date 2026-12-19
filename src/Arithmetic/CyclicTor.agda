{-# OPTIONS --safe --without-K #-}
-- The order of Tor₁(ℤ/m, ℤ/n) is gcd(m, n).
--
-- From the free resolution 0 → ℤ —·m→ ℤ → ℤ/m → 0, Tor₁(ℤ/m, ℤ/n) is the kernel of multiplication by m on ℤ/n,
-- that is {x < n : n ∣ m·x}. With g = gcd(m, n) and n′ = n / g this module proves
--     kernel-to, kernel-from   n ∣ m·x  ⇔  n′ ∣ x                       (Gauss's lemma)
--     multiple-bound           n′·k < n for every k < g
--     multiple-injective       the g multiples are distinct
--     multiple-cover           every kernel element is one of them
-- so the kernel has exactly g elements: |Tor₁(ℤ/m, ℤ/n)| = gcd(m, n). The tensor product ℤ/m ⊗ ℤ/n is ℤ/g as well,
-- which is the classical statement that tensor and first Tor agree for cyclic groups (Weibel, *An Introduction to
-- Homological Algebra*, §3.1).
--
-- Relation to the rest of the development: `Arithmetic.TorLayer` computes the same order for prime powers, where
-- gcd(pᵏ, pᵉ) = p^min(k,e); this is the general modulus. It also names the gap exhibited by
-- `Arithmetic.BaseChangeIntrinsic`: reducing ℤ/d modulo p loses gcd(d, p), which is p exactly when p ∣ d, and that
-- is the Tor term obstructing exactness of − ⊗ 𝔽ₚ.
--
-- Proof of the criterion: cancel g from n ∣ m·x to get n′ ∣ m′·x, and n′ is coprime to m′
-- (`Data.Nat.Coprimality.coprime-/gcd`), so n′ ∣ x (`coprime-divisor`).
module Arithmetic.CyclicTor where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _/_; _<_; NonZero; ≢-nonZero; ≢-nonZero⁻¹)
open import Data.Nat.Properties as NP using (*-comm; *-assoc; *-cancelˡ-≡; *-monoʳ-<)
open import Data.Nat.Divisibility using (_∣_; divides; *-cancelʳ-∣)
open import Data.Nat.DivMod using (m/n*n≡m)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0; n/gcd[m,n]≢0)
open import Data.Nat.Coprimality using (coprime-/gcd; coprime-divisor; sym)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; subst; trans)

module _ (m n : ℕ) .{{_ : NonZero n}} where

  g : ℕ
  g = gcd m n

  private
    instance
      g≢0 : NonZero g
      g≢0 = ≢-nonZero (gcd[m,n]≢0 m n (inj₂ (≢-nonZero⁻¹ n)))

  n′ : ℕ
  n′ = n / g

  m′ : ℕ
  m′ = m / g

  private
    instance
      n′≢0 : NonZero n′
      n′≢0 = ≢-nonZero (n/gcd[m,n]≢0 m n)

  n-split : n′ * g ≡ n
  n-split = m/n*n≡m (gcd[m,n]∣n m n)

  m-split : m′ * g ≡ m
  m-split = m/n*n≡m (gcd[m,n]∣m m n)

  ------------------------------------------------------------------------
  -- The kernel criterion.

  kernel-to : ∀ x → n′ ∣ x → n ∣ m * x
  kernel-to x (divides q eq) = divides (q * m′) (begin
    m * x                 ≡⟨ cong (m *_) eq ⟩
    m * (q * n′)          ≡⟨ cong (λ z → z * (q * n′)) (P.sym m-split) ⟩
    (m′ * g) * (q * n′)   ≡⟨ rearrange m′ g q n′ ⟩
    (q * m′) * (n′ * g)   ≡⟨ cong ((q * m′) *_) n-split ⟩
    (q * m′) * n          ∎)
    where
    open P.≡-Reasoning
    rearrange : ∀ a b c d → (a * b) * (c * d) ≡ (c * a) * (d * b)
    rearrange a b c d = begin
      (a * b) * (c * d)  ≡⟨ *-assoc a b (c * d) ⟩
      a * (b * (c * d))  ≡⟨ cong (a *_) (P.sym (*-assoc b c d)) ⟩
      a * ((b * c) * d)  ≡⟨ cong (λ z → a * (z * d)) (*-comm b c) ⟩
      a * ((c * b) * d)  ≡⟨ cong (a *_) (*-assoc c b d) ⟩
      a * (c * (b * d))  ≡⟨ P.sym (*-assoc a c (b * d)) ⟩
      (a * c) * (b * d)  ≡⟨ cong (λ z → z * (b * d)) (*-comm a c) ⟩
      (c * a) * (b * d)  ≡⟨ cong ((c * a) *_) (*-comm b d) ⟩
      (c * a) * (d * b)  ∎

  kernel-from : ∀ x → n ∣ m * x → n′ ∣ x
  kernel-from x h = coprime-divisor (sym (coprime-/gcd m n)) cancelled
    where
    scaled : (n′ * g) ∣ ((m′ * x) * g)
    scaled = subst₂ (P.sym n-split) shape h
      where
      open import Data.Product.Base using (_,_)
      subst₂ : ∀ {a b c d} → a ≡ c → b ≡ d → a ∣ b → c ∣ d
      subst₂ refl refl p = p
      shape : (m * x) ≡ ((m′ * x) * g)
      shape = begin
        m * x            ≡⟨ cong (_* x) (P.sym m-split) ⟩
        (m′ * g) * x     ≡⟨ *-assoc m′ g x ⟩
        m′ * (g * x)     ≡⟨ cong (m′ *_) (*-comm g x) ⟩
        m′ * (x * g)     ≡⟨ P.sym (*-assoc m′ x g) ⟩
        (m′ * x) * g     ∎
        where open P.≡-Reasoning
    cancelled : n′ ∣ (m′ * x)
    cancelled = *-cancelʳ-∣ g scaled

  ------------------------------------------------------------------------
  -- Exactly g elements.

  multiple-bound : ∀ k → k < g → (n′ * k) < n
  multiple-bound k k<g = subst (n′ * k <_) n-split (*-monoʳ-< n′ k<g)

  multiple-injective : ∀ k l → (n′ * k) ≡ (n′ * l) → k ≡ l
  multiple-injective k l = *-cancelˡ-≡ k l n′

  multiple-kernel : ∀ k → n ∣ m * (n′ * k)
  multiple-kernel k = kernel-to (n′ * k) (divides k (*-comm n′ k))

  multiple-cover : ∀ x → x < n → n ∣ m * x → ∃ λ k → (k < g) × (x ≡ n′ * k)
  multiple-cover x x<n h with kernel-from x h
  ... | divides k eq = k , bound , trans eq (*-comm k n′)
    where
    bound : k < g
    bound = NP.*-cancelˡ-< n′ k g (subst₂′ (trans eq (*-comm k n′)) (P.sym n-split) x<n)
      where
      subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a < b → c < d
      subst₂′ refl refl p = p
