{-# OPTIONS --safe --without-K #-}
-- Method-of-types bound (imports no ATG module).
--
--   multinomial(m₁,…,m_N) · ∏ mᵢ^{mᵢ} ≤ m^m,   m = Σ mᵢ,  0⁰ = 1.
--
-- Binary case (`binomial-term-bound`): C(a+b, a)·aᵃ·bᵇ ≤ (a+b)^{a+b}, the term j = a of the
-- binomial theorem for (a + b)^{a+b} (stdlib `Algebra.Properties.CommutativeSemiring.Binomial.theorem`;
-- all terms are natural numbers).  The list case follows by induction on the iterated-choose
-- definition `Arithmetic.Multinomial.multinomial`.
-- Reference: Cover–Thomas, Elements of Information Theory, 2nd ed., Thm 11.1.3 (type class size);
-- Csiszár–Körner, Information Theory, Lemma 2.3.
module Arithmetic.TypeCounting where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Combinatorics using (_C_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeSemiring)
import Algebra.Properties.CommutativeSemiring.Binomial *-+-commutativeSemiring as B
import Algebra.Definitions.RawSemiring (CommutativeSemiring.rawSemiring *-+-commutativeSemiring) as Raw
open import Data.Vec.Functional using (Vector; tail)
open import Arithmetic.Multinomial
open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  -- stdlib repeated sum and power over ℕ agree with * and ^
  ×≡* : ∀ n x → n Raw.× x ≡ n * x
  ×≡* zero x = refl
  ×≡* (suc n) x = cong (x +_) (×≡* n x)

  ^≡ : ∀ x n → x Raw.^ n ≡ x ^ n
  ^≡ x zero = refl
  ^≡ x (suc n) = cong (x *_) (^≡ x n)

  -- a term of a finite sum is at most the sum
  term≤sum : ∀ {n} (f : Vector ℕ n) i → f i ≤ Raw.sum f
  term≤sum {suc n} f zero = m≤m+n (f zero) _
  term≤sum {suc n} f (suc i) = ≤-trans (term≤sum (tail f) i) (m≤n+m _ (f zero))

  term-value : ∀ x y n (k : Fin (suc n)) j → toℕ k ≡ j →
    B.binomialTerm x y n k ≡ (n C j) * (x ^ j * y ^ (n ∸ j))
  term-value x y n k j e rewrite e =
    trans (×≡* (n C j) _) (cong ((n C j) *_) (cong₂ _*_ (^≡ x j) (^≡ y (n ∸ j))))

-- C(a+b, a)·aᵃ·bᵇ ≤ (a+b)^(a+b).
binomial-term-bound : ∀ a b → ((a + b) C a) * (a ^ a * b ^ b) ≤ (a + b) ^ (a + b)
binomial-term-bound a b = begin
  ((a + b) C a) * (a ^ a * b ^ b)
    ≡⟨ cong (λ t → ((a + b) C a) * (a ^ a * b ^ t)) (sym (m+n∸m≡n a b)) ⟩
  ((a + b) C a) * (a ^ a * b ^ ((a + b) ∸ a))
    ≡⟨ sym (term-value a b (a + b) k a (toℕ-fromℕ< p<)) ⟩
  B.binomialTerm a b (a + b) k
    ≤⟨ term≤sum (B.binomialTerm a b (a + b)) k ⟩
  B.binomialExpansion a b (a + b)
    ≡⟨ sym (B.theorem (a + b) a b) ⟩
  (a + b) Raw.^ (a + b)
    ≡⟨ ^≡ (a + b) (a + b) ⟩
  (a + b) ^ (a + b) ∎
  where
  open ≤-Reasoning
  p< : a < suc (a + b)
  p< = s≤s (m≤m+n a b)
  k : Fin (suc (a + b))
  k = fromℕ< p<

-- Product of mᵢ^mᵢ.
product-powers : List ℕ → ℕ
product-powers [] = 1
product-powers (m ∷ ms) = m ^ m * product-powers ms

type-count-bound : ∀ ms → multinomial ms * product-powers ms ≤ sum ms ^ sum ms
type-count-bound [] = s≤s z≤n
type-count-bound (m ∷ ms) = begin
  (binom * mult) * (m ^ m * P)  ≡⟨ arr binom mult (m ^ m) P ⟩
  binom * (m ^ m * (mult * P))  ≤⟨ *-monoʳ-≤ binom (*-monoʳ-≤ (m ^ m) (type-count-bound ms)) ⟩
  binom * (m ^ m * s ^ s)       ≤⟨ binomial-term-bound m s ⟩
  (m + s) ^ (m + s)         ∎
  where
  open ≤-Reasoning
  s = sum ms
  binom = (m + s) C m
  mult = multinomial ms
  P = product-powers ms
  arr : ∀ c a f b → c * a * (f * b) ≡ c * (f * (a * b))
  arr = solve-∀
