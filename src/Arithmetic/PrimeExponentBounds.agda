{-# OPTIONS --safe --without-K #-}
-- Two facts about the p-adic valuation pv p n = v_p(n) (Arithmetic.PrimeExponent).
--
--   pv-big   n ≥ 1 and n < p  ⇒  v_p(n) = 0         (p ∣ n forces p ≤ n)
--   pv-pos   p prime, p ∣ n, n ≥ 1  ⇒  1 ≤ v_p(n)   (Valuation.divides⇔ with k = 1)
--
-- They make a sum Σ_{p<M} v_p(n)·λ(p) independent of M ≥ n+1, and bound it below by λ(p)
-- for a prime divisor p of n.  `prime-divisor` gives such p for every n ≥ 2, from the prime
-- factorisation of Data.Nat.Primality.Factorisation.
module Arithmetic.PrimeExponentBounds where

open import Arithmetic.PrimeExponent using (pv; pv-prime; pv-nonprime)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n; _*_; _^_; NonZero)
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤; divides)
open import Data.Nat.ListAction using (product)
import Data.Nat.Properties as NP
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Nat.Primality.Factorisation using (factorise; PrimeFactorisation)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
import NumberTheory.Valuation as V

-- v_p(n) = exponent of the canonical factorisation
private
  pv-exp : ∀ q a → Prime (suc (suc q)) → pv (suc (suc q)) (suc a) ≡ V.exponent (V.factorize q (suc a))
  pv-exp q a pp = pv-prime q pp (suc a)

pv-pos : ∀ p a → Prime p → p ∣ suc a → 1 ≤ pv p (suc a)
pv-pos zero a () _
pv-pos (suc zero) a () _
pv-pos (suc (suc q)) a pp d = subst (1 ≤_) (sym (pv-exp q a pp))
  (Equivalence.to (V.divides⇔ q (V.factorize q (suc a)) 1) (subst (_∣ suc a) (sym (NP.^-identityʳ (suc (suc q)))) d))

pv-big : ∀ p a → suc a < p → pv p (suc a) ≡ 0
pv-big zero a ()
pv-big (suc zero) a (s≤s ())
pv-big (suc (suc q)) a lt = go (prime? (suc (suc q)))
  where
  go : Dec (Prime (suc (suc q))) → pv (suc (suc q)) (suc a) ≡ 0
  go (no np) = pv-nonprime q np (suc a)
  go (yes pp) = zero-exp (V.exponent (V.factorize q (suc a))) refl (pv-exp q a pp)
    where
    zero-exp : ∀ e → e ≡ V.exponent (V.factorize q (suc a)) → pv (suc (suc q)) (suc a) ≡ e → pv (suc (suc q)) (suc a) ≡ 0
    zero-exp zero _ h = h
    zero-exp (suc e) eq h = ⊥-elim (NP.<⇒≱ lt (∣⇒≤ (subst (_∣ suc a) (NP.^-identityʳ (suc (suc q)))
      (Equivalence.from (V.divides⇔ q (V.factorize q (suc a)) 1) (subst (1 ≤_) eq (s≤s z≤n))))))

-- every n ≥ 2 has a prime divisor
prime-divisor : ∀ a → ∃ λ p → Prime p × p ∣ suc (suc a)
prime-divisor a = go (PrimeFactorisation.factors F) (PrimeFactorisation.isFactorisation F) (PrimeFactorisation.factorsPrime F)
  where
  F = factorise (suc (suc a))
  go : ∀ ps → suc (suc a) ≡ product ps → All Prime ps → ∃ λ p → Prime p × p ∣ suc (suc a)
  go [] () []
  go (p ∷ ps) eq (pp ∷ _) = p , pp , divides (product ps) (trans eq (NP.*-comm p (product ps)))
