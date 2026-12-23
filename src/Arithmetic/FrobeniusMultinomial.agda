{-# OPTIONS --safe --without-K #-}
-- Frobenius multinomial divisibility: for a prime p, q = p^v and a list d of natural numbers with
-- sum q and at least two positive entries, p divides the multinomial coefficient q!/∏ dᵢ!
-- (`frobenius-multinomial`).  Imports no ATG module.
--
-- Proof.  (1) Absorption, (k+1)·C(n+1,k+1) = (n+1)·C(n,k), from C(n,k)·k!·(n−k)! = n!
-- (`absorption`).  (2) For 0 < m < p^v, p ∣ C(p^v, m) (`prime-power-binomial`): write m = p^e·u with
-- p ∤ u, so e < v; absorption gives u·C = p^(v−e)·C(p^v−1, m−1), hence p ∣ u·C, and p ∤ u.
-- (3) Induct on the iterated-choose definition `Arithmetic.Multinomial.multinomial`: a leading 0 is
-- skipped; a leading m > 0 leaves a positive remainder, so 0 < m < p^v.
-- Reference: p ∣ C(p^v, m) for 0 < m < p^v is Lucas/Kummer; the multinomial form is the coefficient
-- reason for (x₁+…+x_k)^(p^v) ≡ Σ xᵢ^(p^v) (mod p), the Frobenius congruence of
-- `Algebra.Frobenius` (agda-polynomial-algebra).
open import Data.Nat.Base using (ℕ)
module Arithmetic.FrobeniusMultinomial (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; n≤o⇒m^n∣m^o; m∣m*n; ∣⇒≤)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Nat.Combinatorics using (_C_; _!≢0)
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Arithmetic.Multinomial
open import NumberTheory.Valuation q using (p; Factorization; factorize; exponent; unit; equation; coprime)

-- (k+1)·C(n+1,k+1) = (n+1)·C(n,k)
absorption : ∀ n k → k ≤ n → suc k * (suc n C suc k) ≡ suc n * (n C k)
absorption n k k≤n = *-cancelʳ-≡ _ _ (k ! * (n ∸ k) !) {{k !* (n ∸ k) !≢0}} (begin
  suc k * (suc n C suc k) * (k ! * (n ∸ k) !)
    ≡⟨ regroup (suc k) (suc n C suc k) (k !) ((n ∸ k) !) ⟩
  (suc n C suc k) * (suc k ! * (suc n ∸ suc k) !)
    ≡⟨ choose-factorial (suc n) (suc k) (s≤s k≤n) ⟩
  suc n !
    ≡⟨⟩
  suc n * n !
    ≡⟨ cong (suc n *_) (sym (choose-factorial n k k≤n)) ⟩
  suc n * ((n C k) * (k ! * (n ∸ k) !))
    ≡⟨ sym (*-assoc (suc n) (n C k) _) ⟩
  suc n * (n C k) * (k ! * (n ∸ k) !) ∎)
  where
  open ≡-Reasoning
  open import Data.Nat.Combinatorics using (_!*_!≢0)
  regroup : ∀ a c f g → a * c * (f * g) ≡ c * ((a * f) * g)
  regroup = solve-∀

-- p ∣ C(p^v, m) for 0 < m < p^v.
prime-power-binomial : Prime p → ∀ v m → 0 < m → m < p ^ v → p ∣ ((p ^ v) C m)
prime-power-binomial pp v zero () _
prime-power-binomial pp v (suc k) _ m<N = go (p ^ v) refl m<N
  where
  go : ∀ N → N ≡ p ^ v → suc k < N → p ∣ (N C suc k)
  go zero _ ()
  go (suc n) N≡ m<N = result
    where
    F = factorize (suc k)
    e = exponent F
    u = unit F
    eq : suc k ≡ p ^ e * u
    eq = equation F

    e<v : e < v
    e<v with ≤-<-connex v e
    ... | inj₂ e<v = e<v
    ... | inj₁ v≤e = ⊥-elim (<⇒≱ m<N (subst (_≤ suc k) (sym N≡) (∣⇒≤ (subst (p ^ v ∣_) (sym eq)
                       (∣-trans (n≤o⇒m^n∣m^o p v≤e) (m∣m*n u))))))
      where open import Data.Nat.Divisibility using (m∣m*n)
            open import Data.Sum.Base using (inj₁; inj₂)

    t = v ∸ suc e
    v≡ : v ≡ suc e + t
    v≡ = sym (m+[n∸m]≡n e<v)

    pe≢0 : NonZero (p ^ e)
    pe≢0 = m^n≢0 p e

    abs : suc k * (suc n C suc k) ≡ suc n * (n C k)
    abs = absorption n k (<⇒≤ (s≤s⁻¹ m<N))

    key : u * (suc n C suc k) ≡ (p * p ^ t) * (n C k)
    key = *-cancelˡ-≡ _ _ (p ^ e) {{pe≢0}} (begin
      p ^ e * (u * (suc n C suc k))        ≡⟨ sym (*-assoc (p ^ e) u _) ⟩
      p ^ e * u * (suc n C suc k)           ≡⟨ cong (_* (suc n C suc k)) (sym eq) ⟩
      suc k * (suc n C suc k)               ≡⟨ abs ⟩
      suc n * (n C k)                       ≡⟨ cong (_* (n C k)) (trans N≡ (cong (p ^_) v≡)) ⟩
      p ^ (suc e + t) * (n C k)             ≡⟨ cong (_* (n C k)) (trans (^-distribˡ-+-* p (suc e) t) (shuffle (p ^ e) (p ^ t))) ⟩
      (p ^ e * (p * p ^ t)) * (n C k)       ≡⟨ *-assoc (p ^ e) _ _ ⟩
      p ^ e * ((p * p ^ t) * (n C k)) ∎)
      where open ≡-Reasoning
            shuffle : ∀ a b → p * a * b ≡ a * (p * b)
            shuffle a b = gen p a b
              where gen : ∀ x a b → x * a * b ≡ a * (x * b)
                    gen = solve-∀

    div-uC : p ∣ u * (suc n C suc k)
    div-uC = subst (p ∣_) (sym key) (divides (p ^ t * (n C k)) (solve-shape p (p ^ t) (n C k)))
      where solve-shape : ∀ a b c → (a * b) * c ≡ (b * c) * a
            solve-shape = solve-∀

    result : p ∣ (suc n C suc k)
    result with euclidsLemma u (suc n C suc k) pp div-uC
    ... | inj₁ p∣u = ⊥-elim (coprime F p∣u)
    ... | inj₂ p∣C = p∣C
      where open import Data.Sum.Base using (inj₁; inj₂)

-- Number of positive entries.
positives : List ℕ → ℕ
positives [] = 0
positives (zero ∷ ms) = positives ms
positives (suc m ∷ ms) = suc (positives ms)

private
  positive⇒sum : ∀ ms → 1 ≤ positives ms → 0 < sum ms
  positive⇒sum (zero ∷ ms) h = positive⇒sum ms h
  positive⇒sum (suc m ∷ ms) h = s≤s z≤n

  C-zero : ∀ n → n C 0 ≡ 1
  C-zero n = *-cancelʳ-≡ _ 1 (0 ! * (n ∸ 0) !) {{0 !* (n ∸ 0) !≢0}}
    (trans (choose-factorial n 0 z≤n) (sym (trans (cong (1 *_) (*-identityˡ (n !))) (*-identityˡ (n !)))))
    where open import Data.Nat.Combinatorics using (_!*_!≢0)

-- p ∣ q!/∏ dᵢ! when q = p^v = Σ d and at least two entries are positive.
frobenius-multinomial : Prime p → ∀ v ds → sum ds ≡ p ^ v → 2 ≤ positives ds → p ∣ multinomial ds
frobenius-multinomial pp v [] _ ()
frobenius-multinomial pp v (zero ∷ ms) s≡ h =
  subst (p ∣_) (sym (trans (cong (_* multinomial ms) (C-zero (sum ms))) (+-identityʳ _)))
        (frobenius-multinomial pp v ms s≡ h)
frobenius-multinomial pp v (suc m ∷ ms) s≡ (s≤s h) =
  ∣-trans (subst (λ x → p ∣ (x C suc m)) (sym s≡) pb) (m∣m*n (multinomial ms))
  where
  pb : p ∣ (p ^ v C suc m)
  pb = prime-power-binomial pp v (suc m) (s≤s z≤n) (subst (suc m <_) s≡ (m<m+n (suc m) (positive⇒sum ms h)))
