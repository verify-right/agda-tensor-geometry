{-# OPTIONS --safe --without-K #-}
-- Local AM–GM step of the adelic comparison for integer matrices, without division.
-- For a prime p (any base works), exponents e : Fin q → ℕ bounded by E, and ℓ : ℕ,
--   q^q · p^(ℓ·q·E) ≤ (∑ⱼ p^(ℓ·(E − eⱼ)))^q · p^(ℓ·∑ⱼ eⱼ).
-- With |dⱼ|_p = p^(−eⱼ) this is (1/q)·∑ⱼ |dⱼ|_p^ℓ ≥ (∏ⱼ |dⱼ|_p)^(ℓ/q), the inequality used
-- at each prime in Theorem 13.3 of the ATG book, multiplied through by p^(ℓ·q·E).
-- Proof: `Algebra.AMGM.amgm` at xⱼ = p^(ℓ·(E − eⱼ)), whose product times p^(ℓ·∑ eⱼ) is p^(ℓ·q·E).
module Algebra.LocalMean where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_)
open import Data.Nat.Properties
  using (≤-trans; ≤-reflexive; *-monoˡ-≤; m∸n+n≡m; ^-distribˡ-+-*; ^-*-assoc; *-assoc; *-comm; *-distribˡ-+; *-identityʳ; +-assoc; +-comm)
open import Data.Fin.Base using (Fin; zero; suc)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.AMGM using (sum; prod; amgm)

private
  -- ∏ⱼ p^(fⱼ) = p^(∑ⱼ fⱼ).
  prod-pow : ∀ {q} p (f : Fin q → ℕ) → prod (λ j → p ^ f j) ≡ p ^ sum f
  prod-pow {zero} p f = refl
  prod-pow {suc q} p f = trans (cong (p ^ f zero *_) (prod-pow p (f ∘ suc))) (sym (^-distribˡ-+-* p (f zero) (sum f′)))
    where f′ = f ∘ suc

  -- ∑ⱼ ℓ·(E − eⱼ) + ℓ·∑ⱼ eⱼ = ℓ·(q·E) when eⱼ ≤ E.
  balance : ∀ {q} ℓ E (e : Fin q → ℕ) → (∀ j → e j ≤ E) →
    sum (λ j → ℓ * (E ∸ e j)) + ℓ * sum e ≡ ℓ * (q * E)
  balance {zero} ℓ E e le = refl
  balance {suc q} ℓ E e le = begin
      (ℓ * (E ∸ e zero) + s) + ℓ * (e zero + sum (e ∘ suc))
    ≡⟨ cong ((ℓ * (E ∸ e zero) + s) +_) (*-distribˡ-+ ℓ (e zero) _) ⟩
      (ℓ * (E ∸ e zero) + s) + (ℓ * e zero + ℓ * sum (e ∘ suc))
    ≡⟨ shuffle (ℓ * (E ∸ e zero)) s (ℓ * e zero) (ℓ * sum (e ∘ suc)) ⟩
      (ℓ * (E ∸ e zero) + ℓ * e zero) + (s + ℓ * sum (e ∘ suc))
    ≡⟨ cong₂ _+_ (trans (sym (*-distribˡ-+ ℓ (E ∸ e zero) (e zero))) (cong (ℓ *_) (m∸n+n≡m (le zero))))
                 (balance ℓ E (e ∘ suc) (le ∘ suc)) ⟩
      ℓ * E + ℓ * (q * E)
    ≡⟨ sym (*-distribˡ-+ ℓ E (q * E)) ⟩
      ℓ * (suc q * E) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    s = sum (λ j → ℓ * (E ∸ e (suc j)))
    shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    shuffle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d))
      (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))
    import Relation.Binary.PropositionalEquality

local-mean : ∀ {q} p ℓ E (e : Fin q → ℕ) → (∀ j → e j ≤ E) →
  q ^ q * p ^ (ℓ * (q * E)) ≤ sum (λ j → p ^ (ℓ * (E ∸ e j))) ^ q * p ^ (ℓ * sum e)
local-mean {q} p ℓ E e le = subst (_≤ sum x ^ q * p ^ (ℓ * sum e)) eq (*-monoˡ-≤ (p ^ (ℓ * sum e)) (amgm q x))
  where
  x = λ j → p ^ (ℓ * (E ∸ e j))
  eq : q ^ q * prod x * p ^ (ℓ * sum e) ≡ q ^ q * p ^ (ℓ * (q * E))
  eq = trans (*-assoc (q ^ q) (prod x) _) (cong (q ^ q *_)
         (trans (cong (_* p ^ (ℓ * sum e)) (prod-pow p (λ j → ℓ * (E ∸ e j))))
         (trans (sym (^-distribˡ-+-* p (sum (λ j → ℓ * (E ∸ e j))) (ℓ * sum e))) (cong (p ^_) (balance ℓ E e le)))))
