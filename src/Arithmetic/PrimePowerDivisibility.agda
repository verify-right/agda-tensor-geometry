{-# OPTIONS --safe --without-K #-}
-- Local-global divisibility in ℕ: n ∣ X as soon as p^e ∣ X for every prime power p^e dividing n.
--
--   `prime-powers⇒∣ : (∀ p e → Prime p → p^e ∣ n → p^e ∣ X) → n ∣ X`   (n ≥ 1).
--
-- Proof: strong induction on n. For n > 1 pick a prime p ∣ n and write n = p^e·u with p ∤ u
-- (`NumberTheory.Valuation.factorize`). Then u < n, the hypothesis restricts to u, so u ∣ X by induction;
-- p^e ∣ X by hypothesis; p^e and u are coprime, hence p^e·u ∣ X (`coprime-∣-*`).
-- This is the Chinese remainder theorem for divisibility; it is the form used to reduce congruences
-- modulo n to congruences modulo prime powers (`Arithmetic.BigDworkSufficient`).
-- Reference: Hardy–Wright, An Introduction to the Theory of Numbers, Thm. 2 (fundamental theorem of arithmetic).
module Arithmetic.PrimePowerDivisibility where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; NonZero; _<_; _≤_; _^_; _*_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides; quotient; ∣-trans; ∣-refl; 1∣_; m∣m*n; n∣m*n; _∣?_)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor; 1-coprimeTo)
open import Data.Nat.Induction using (<-rec)
open import Data.Nat.Primality using (Prime; prime⇒nonZero; prime⇒irreducible; euclidsLemma; ¬prime[0]; ¬prime[1])
open import Data.Nat.Primality.Factorisation using (factorise; PrimeFactorisation)
open PrimeFactorisation
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.ListAction using (product)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Product.Base using (_×_; _,_; Σ-syntax)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
import NumberTheory.Valuation as V

private
  module C = Data.Nat.Coprimality

-- Coprimality is closed under products on the left.
coprime-* : ∀ {a b u} → Coprime a u → Coprime b u → Coprime (a * b) u
coprime-* {a} ca cb {d} (dab , du) = cb (coprime-divisor dca dab , du)
  where dca : Coprime d a
        dca {k} (kd , ka) = ca (ka , ∣-trans kd du)

coprime-^ : ∀ {p u} e → Coprime p u → Coprime (p ^ e) u
coprime-^ zero cp = 1-coprimeTo _
coprime-^ (suc e) cp = coprime-* cp (coprime-^ e cp)

-- Coprime divisors multiply.
coprime-∣-* : ∀ {a b X} → Coprime a b → a ∣ X → b ∣ X → a * b ∣ X
coprime-∣-* {a} {b} cab (divides x eqa) (divides y eqb) with coprime-divisor (C.sym cab) (divides y (trans (NP.*-comm a x) (trans (sym eqa) eqb)))
... | divides z eqx = divides z (trans eqa (trans (cong (_* a) eqx) (trans (NP.*-assoc z b a) (cong (z *_) (NP.*-comm b a)))))

-- Every n ≥ 2 has a prime divisor.
prime-divisor : ∀ n .{{_ : NonZero n}} → 2 ≤ n → Σ[ p ∈ ℕ ] Prime p × p ∣ n
prime-divisor n 2≤n with factorise n
... | pf with factors pf | isFactorisation pf | factorsPrime pf
... | [] | eq | _ = ⊥-elim (NP.<⇒≢ 2≤n (sym eq))
... | f ∷ fs | eq | pr ∷ _ = f , pr , subst (f ∣_) (sym eq) (m∣m*n (product fs))

-- n = p^e·u with p ∤ u, e ≥ 1 and u < n, for a prime divisor p of n.
split : ∀ q n .{{_ : NonZero n}} → suc (suc q) ∣ n →
  Σ[ e ∈ ℕ ] Σ[ u ∈ ℕ ] (n ≡ suc (suc q) ^ e * u) × (¬ suc (suc q) ∣ u) × (u < n) × (1 ≤ e) × (1 ≤ u)
split q n pn with V.factorize q n
... | V.factorization zero u eq cop = ⊥-elim (cop (subst (suc (suc q) ∣_) (trans eq (NP.+-identityʳ u)) pn))
... | V.factorization (suc e) u eq cop = suc e , u , eq , cop , lt , s≤s z≤n , u≥1
  where
  P = suc (suc q) ^ suc e
  u≥1 : 1 ≤ u
  u≥1 = NP.n≢0⇒n>0 (λ u≡0 → ℕ.≢-nonZero⁻¹ n (trans eq (trans (cong (P *_) u≡0) (NP.*-zeroʳ P))))
  instance _ = ℕ.>-nonZero u≥1
  instance _ = NP.m^n≢0 (suc (suc q)) e
  1<P : 1 < P
  1<P = NP.<-≤-trans (s≤s (s≤s z≤n)) (NP.m≤m*n (suc (suc q)) (suc (suc q) ^ e))
  lt : u < n
  lt = subst (u <_) (sym eq) (subst (_< P * u) (NP.*-identityˡ u) (NP.*-monoˡ-< u 1<P))

-- Local-global divisibility.
prime-powers⇒∣ : ∀ n X → 1 ≤ n → (∀ p e → Prime p → p ^ e ∣ n → p ^ e ∣ X) → n ∣ X
prime-powers⇒∣ n₀ X = <-rec (λ n → 1 ≤ n → (∀ p e → Prime p → p ^ e ∣ n → p ^ e ∣ X) → n ∣ X) (λ n ih → step n (λ {m} → ih {m})) n₀
  where
  step : ∀ n → (∀ {m} → m < n → 1 ≤ m → (∀ p e → Prime p → p ^ e ∣ m → p ^ e ∣ X) → m ∣ X) →
         1 ≤ n → (∀ p e → Prime p → p ^ e ∣ n → p ^ e ∣ X) → n ∣ X
  step 1 ih n≥1 h = 1∣ X
  step n@(suc (suc n′)) ih n≥1 h with prime-divisor n (s≤s (s≤s z≤n))
  ... | zero , pr , _ = ⊥-elim (¬prime[0] pr)
  ... | suc zero , pr , _ = ⊥-elim (¬prime[1] pr)
  ... | suc (suc q) , pr , pn with split q n pn
  ... | e , u , eq , cop , lt , _ , u≥1 = subst (_∣ X) (sym eq) (coprime-∣-* (coprime-^ e cp) pe∣X u∣X)
    where
    pe∣n : suc (suc q) ^ e ∣ n
    pe∣n = subst (suc (suc q) ^ e ∣_) (sym eq) (m∣m*n u)
    pe∣X : suc (suc q) ^ e ∣ X
    pe∣X = h _ e pr pe∣n
    u∣n : u ∣ n
    u∣n = subst (u ∣_) (sym eq) (n∣m*n (suc (suc q) ^ e))
    u∣X : u ∣ X
    u∣X = ih lt u≥1 (λ r f pr′ rf → h r f pr′ (∣-trans rf u∣n))
    cp : Coprime (suc (suc q)) u
    cp {d} (dp , du) with prime⇒irreducible pr dp
    ... | inj₁ d≡1 = d≡1
    ... | inj₂ refl = ⊥-elim (cop du)
