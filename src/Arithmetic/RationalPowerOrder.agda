{-# OPTIONS --safe --without-K #-}
-- Comparison of logarithms with rational denominators, using powers only.
-- log A / d  ≤  log B / d′   is defined as   A^d′ ≤ B^d   (naturals A, B; d, d′ ≥ 1).
-- This is the integer cross-multiplication of the formal ordered group of rational powers;
-- no analytic logarithm is used.  With one denominator d it is A ≤ B, and it is transitive.
module Arithmetic.RationalPowerOrder where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary.Negation using (contraposition)

-- n-th powers reflect and preserve ≤.
pow-≤-iff : ∀ {A B} e → .{{_ : NonZero e}} → (A ≤ B → A ^ e ≤ B ^ e) × (A ^ e ≤ B ^ e → A ≤ B)
pow-≤-iff {A} {B} e = ^-monoˡ-≤ e , λ h → ≮⇒≥ (λ B<A → ≤⇒≯ h (^-monoˡ-< e B<A))

-- log A / d ≤ log B / d′
LogLE : ℕ → ℕ → ℕ → ℕ → Set
LogLE A d B d′ = A ^ d′ ≤ B ^ d

-- A common denominator compares the numbers themselves.
same-denominator : ∀ {A B d} → .{{_ : NonZero d}} → (LogLE A d B d → A ≤ B) × (A ≤ B → LogLE A d B d)
same-denominator {d = d} = proj₂ (pow-≤-iff d) , proj₁ (pow-≤-iff d)

private
  swap-pow : ∀ A a b → (A ^ a) ^ b ≡ (A ^ b) ^ a
  swap-pow A a b = trans (^-*-assoc A a b) (trans (cong (A ^_) (*-comm a b)) (sym (^-*-assoc A b a)))

reflLog : ∀ {A d} → LogLE A d A d
reflLog = ≤-refl

-- log A/d ≤ log B/d′ and log B/d′ ≤ log C/d″ give log A/d ≤ log C/d″.
transLog : ∀ {A B C d d′ d″} → .{{_ : NonZero d′}} →
  LogLE A d B d′ → LogLE B d′ C d″ → LogLE A d C d″
transLog {A} {B} {C} {d} {d′} {d″} h₁ h₂ =
  proj₂ (pow-≤-iff d′) (begin
    (A ^ d″) ^ d′   ≡⟨ swap-pow A d″ d′ ⟩
    (A ^ d′) ^ d″   ≤⟨ ^-monoˡ-≤ d″ h₁ ⟩
    (B ^ d) ^ d″    ≡⟨ swap-pow B d d″ ⟩
    (B ^ d″) ^ d    ≤⟨ ^-monoˡ-≤ d h₂ ⟩
    (C ^ d′) ^ d    ≡⟨ swap-pow C d′ d ⟩
    (C ^ d) ^ d′ ∎)
  where open ≤-Reasoning
