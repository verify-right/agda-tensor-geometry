{-# OPTIONS --safe --without-K #-}
-- Finite products ∏_{p ∈ [2, i+1]} p^{a(p)} over exponent vectors a : ℕ → ℕ, and the identity
-- ∏_p p^{λ(n)(p)} = n for 1 ≤ n ≤ i+1 (the fundamental theorem of arithmetic, existence half,
-- read through the exponent vector of `Arithmetic.PrimeExponent`).
module Arithmetic.PrimeProduct where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.ListAction using (product)
open import Data.Nat.Primality using (Prime; prime?; prime⇒nonZero; productOfPrimes≢0)
open import Data.Nat.Primality.Factorisation using (factorise; PrimeFactorisation)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality
open import Arithmetic.PrimeExponent

Vecℕ : Set
Vecℕ = ℕ → ℕ

-- Σ_{p ∈ [2,i+1]} f p  and  ∏_{p ∈ [2,i+1]} p^{a p}
Sm : ℕ → (ℕ → ℕ) → ℕ
Sm zero f = 0
Sm (suc i) f = Sm i f + f (2 + i)

Pr : ℕ → Vecℕ → ℕ
Pr zero a = 1
Pr (suc i) a = Pr i a * (2 + i) ^ a (2 + i)

Pr-ext : ∀ i {a b} → (∀ k → k < i → a (2 + k) ≡ b (2 + k)) → Pr i a ≡ Pr i b
Pr-ext zero h = refl
Pr-ext (suc i) {a} {b} h = cong₂ _*_ (Pr-ext i (λ k k<i → h k (m<n⇒m<1+n k<i)))
  (cong ((2 + i) ^_) (h i (n<1+n i)))

Pr-pos : ∀ i a → 1 ≤ Pr i a
Pr-pos zero a = s≤s z≤n
Pr-pos (suc i) a = *-mono-≤ (Pr-pos i a) (m^n>0 (2 + i) (a (2 + i)))

Pr-add : ∀ i a b → Pr i (λ p → a p + b p) ≡ Pr i a * Pr i b
Pr-add zero a b = refl
Pr-add (suc i) a b = trans (cong₂ _*_ (Pr-add i a b) (^-distribˡ-+-* (2 + i) (a (2 + i)) (b (2 + i))))
  (regroup (Pr i a) (Pr i b) ((2 + i) ^ a (2 + i)) ((2 + i) ^ b (2 + i)))
  where
  regroup : ∀ x y u v → x * y * (u * v) ≡ x * u * (y * v)
  regroup = solve-∀

Pr-mono : ∀ i {a b} → (∀ p → a p ≤ b p) → Pr i a ≤ Pr i b
Pr-mono zero h = ≤-refl
Pr-mono (suc i) h = *-mono-≤ (Pr-mono i h) (^-monoʳ-≤ (2 + i) (h (2 + i)))

-- 2^{Σ a} ≤ ∏ p^{a p}
Pr-exp : ∀ i a → 2 ^ Sm i a ≤ Pr i a
Pr-exp zero a = ≤-refl
Pr-exp (suc i) a = ≤-trans (≤-reflexive (^-distribˡ-+-* 2 (Sm i a) (a (2 + i))))
  (*-mono-≤ (Pr-exp i a) (^-monoˡ-≤ (a (2 + i)) (s≤s (s≤s z≤n))))

-- pv at an index different from a prime r
pv-ne : ∀ p r → Prime r → p ≢ r → pv p r ≡ 0
pv-ne zero r pr ne = refl
pv-ne (suc zero) r pr ne = refl
pv-ne (suc (suc q)) r pr ne = by (prime? (suc (suc q)))
  where
  by : Dec (Prime (suc (suc q))) → pv (suc (suc q)) r ≡ 0
  by (yes pp) = pv-other q r pp pr ne
  by (no np) = pv-nonprime q np r

Pr-one : ∀ i {a} → (∀ k → k < i → a (2 + k) ≡ 0) → Pr i a ≡ 1
Pr-one zero h = refl
Pr-one (suc i) {a} h = trans (cong₂ _*_ (Pr-one i (λ k k<i → h k (m<n⇒m<1+n k<i))) (cong ((2 + i) ^_) (h i (n<1+n i)))) refl

private
  ne-index : ∀ {k j} → k ≢ j → 2 + k ≢ 2 + j
  ne-index ne h = ne (suc-injective (suc-injective h))

-- The product of the exponent vector of a prime j+2 is that prime.
Pr-single : ∀ j i → Prime (2 + j) → j < i → Pr i (λ′ (2 + j)) ≡ 2 + j
Pr-single j (suc i) pp (s≤s j≤i) = step (<-cmp j i)
  where
  step : Tri (j < i) (j ≡ i) (j > i) → Pr (suc i) (λ′ (2 + j)) ≡ 2 + j
  step (tri< j<i _ _) =
    trans (cong₂ _*_ (Pr-single j i pp j<i)
                     (cong ((2 + i) ^_) (pv-ne (2 + i) (2 + j) pp (ne-index (λ e → <⇒≢ j<i (sym e))))))
          (*-identityʳ (2 + j))
  step (tri≈ _ refl _) =
    trans (cong₂ _*_ (Pr-one j (λ k k<j → pv-ne (2 + k) (2 + j) pp (ne-index (<⇒≢ k<j))))
                     (cong ((2 + j) ^_) (pv-self j pp)))
          (trans (*-identityˡ ((2 + j) ^ 1)) (^-identityʳ (2 + j)))
  step (tri> _ _ j>i) = ⊥-elim (<⇒≱ j>i j≤i)

-- λ is multiplicative on nonzero numbers
λ-mul : ∀ a b .{{_ : NonZero a}} .{{_ : NonZero b}} p → pv p (a * b) ≡ pv p a + pv p b
λ-mul (suc a) (suc b) p = pv-mul p a b

prime-2+ : ∀ {q} → Prime q → ∃ λ j → q ≡ 2 + j
prime-2+ {zero} ()
prime-2+ {suc zero} ()
prime-2+ {suc (suc j)} pp = j , refl

Pr-product : ∀ i fs → All Prime fs → product fs ≤ suc i → Pr i (λ′ (product fs)) ≡ product fs
Pr-product i [] [] le = Pr-one i (λ k _ → pv-1 (2 + k))
Pr-product i (q ∷ fs) (pq ∷ pfs) le = cons (prime-2+ pq)
  where
  cons : ∃ (λ j → q ≡ 2 + j) → Pr i (λ′ (q * product fs)) ≡ q * product fs
  cons (j , refl) = trans (Pr-ext i (λ k _ → λ-mul (2 + j) (product fs) (2 + k)))
    (trans (Pr-add i (λ p → pv p (2 + j)) (λ p → pv p (product fs)))
      (cong₂ _*_ (Pr-single j i pq (≤-pred (≤-trans (m≤m*n (2 + j) (product fs)) le)))
                 (Pr-product i fs pfs (≤-trans (m≤n*m (product fs) (2 + j)) le))))
    where instance _ = productOfPrimes≢0 pfs

-- The exponent vector recovers n.
Pr-λ : ∀ i n → 1 ≤ n → n ≤ suc i → Pr i (λ′ n) ≡ n
Pr-λ i n 1≤n n≤ = go n (sym (PrimeFactorisation.isFactorisation pf)) n≤
  where
  instance _ = >-nonZero 1≤n
  pf = factorise n
  go : ∀ m → product (PrimeFactorisation.factors pf) ≡ m → m ≤ suc i → Pr i (λ′ m) ≡ m
  go m refl le = Pr-product i (PrimeFactorisation.factors pf) (PrimeFactorisation.factorsPrime pf) le
