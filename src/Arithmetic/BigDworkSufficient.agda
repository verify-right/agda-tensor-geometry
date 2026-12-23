{-# OPTIONS --safe --without-K #-}
-- Sufficiency of the big Dwork congruences over ℤ (Dwork's lemma for big Witt vectors).
--
-- A sequence g : ℕ → ℤ satisfies `Dwork g` when, for all primes p and n ≥ 1 with p^k ∣ n,
--     p^(k+1) ∣ g(pn) − g(n).                                                   (k = v_p(n) is the strongest case)
-- `Arithmetic.BigDworkNecessary` shows `Dwork (ghost a)` for every a. Conversely:
--   `dwork-construct g : Dwork g → Σ a. (∀ n ≥ 1. ghost a n ≡ g n) × (any b with ghost b = g on n ≥ 1 equals a on n ≥ 1)`.
-- Proof. The equation g_n = Σ_{d∣n} d·a_d^(n/d) determines a_n = (g_n − R_n)/n, R_n = Σ_{d<n, d∣n} d·a_d^(n/d)
-- (`ghost-top`), so the content is n ∣ g_n − R_n when a_d, d < n, solve the equations below n (`divisible`).
-- By `Arithmetic.PrimePowerDivisibility` it suffices to show p^e ∣ g_n − R_n for p^e ∣ n, e = k+1, n = p·n′, p^k ∣ n′.
-- Then g_n ≡ g_n′ = ghost a n′ (hypothesis, induction) and ghost a n ≡ ghost a n′ (necessity, valid for any value a_n)
-- modulo p^e, while ghost a n = R_n + n·a_n with p^e ∣ n (`prime-step`).
-- The sequence is built by induction on N: a sequence solving the equations up to N is extended by updating
-- the entry N+1 only (`upd`); entries never change afterwards, so the diagonal is the solution (`coherent`).
-- Uniqueness is `Arithmetic.BigDwork.ghost-injective`.
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §17 (Dwork's lemma, big Witt vectors).
-- Constructive counterpart: the quotient a_n is computed from the divisibility witness.
module Arithmetic.BigDworkSufficient where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _^_; NonZero; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (divides; n∣m*n; *-monoʳ-∣; 1∣_) renaming (_∣_ to _∣ₙ_)
open import Data.Nat.Primality using (Prime; ¬prime[0]; ¬prime[1])
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n; ∣m⇒∣m*n; ∣⇒∣ᵤ; ∣ᵤ⇒∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Tactic.RingSolver as NS
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Finite.SumZ using (sumZ; sumZ-cong)
open import Arithmetic.BigDwork using (term; ghost; term-ext; ghost-top; ghost-injective)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.PrimePowerDivisibility using (prime-powers⇒∣)
import Arithmetic.BigDworkNecessary as Nec

Dwork : (ℕ → ℤ) → Set
Dwork g = ∀ p k n → Prime p → 1 ≤ n → p ^ k ∣ₙ n → pw p (suc k) ∣ (g (p ℕ.* n) - g n)

private
  swap : ∀ c p d → c ℕ.* (p ℕ.* d) ≡ p ℕ.* (c ℕ.* d)
  swap = NS.solve-∀

  toℤ : ∀ {x y} → x ∣ₙ y → + x ∣ + y
  toℤ = ∣ᵤ⇒∣

  -- p = q + 2 for a prime p.
  prime≥2 : ∀ p → Prime p → Σ[ q ∈ ℕ ] p ≡ suc (suc q)
  prime≥2 zero pr = ⊥-elim (¬prime[0] pr)
  prime≥2 (suc zero) pr = ⊥-elim (¬prime[1] pr)
  prime≥2 (suc (suc q)) pr = q , refl

-- Necessity restated for all primes.
ghost-dwork : ∀ a → Dwork (ghost a)
ghost-dwork a p k n pr n≥1 pk with prime≥2 p pr
... | q , refl = Nec.dwork-necessary q pr a n k n≥1 pk

------------------------------------------------------------------------
-- The per-prime step.

module PerPrime (q : ℕ) (pp : Prime (suc (suc q))) where
  P = suc (suc q)

  private
    eq : ∀ G H R M A → G - R ≡ ((G - H) - ((R + M * A) - H)) + M * A
    eq = solve-∀

  -- For P^k ∣ n, g_(Pn) ≡ g_n = ghost a n (mod P^(k+1)), any a: P^(k+1) ∣ g_(Pn) − R_(Pn).
  prime-step : ∀ (g a : ℕ → ℤ) (n k : ℕ) → 1 ≤ n → P ^ k ∣ₙ n → pw P (suc k) ∣ (g (P ℕ.* n) - g n) → ghost a n ≡ g n →
    pw P (suc k) ∣ (g (P ℕ.* n) - sumZ (P ℕ.* n) (term a (P ℕ.* n)))
  prime-step g a n k n≥1 pk h1 ih = subst (pw P (suc k) ∣_) (sym eqN) combo
    where
    instance _ = ℕ.>-nonZero n≥1
    instance _ = NP.m*n≢0 P n
    N : ℕ
    N = P ℕ.* n
    R : ℤ
    R = sumZ N (term a N)
    eqN : g N - R ≡ ((g N - g n) - ((R + + N * a N) - g n)) + + N * a N
    eqN = eq (g N) (g n) R (+ N) (a N)
    h2 : pw P (suc k) ∣ (ghost a N - ghost a n)
    h2 = Nec.dwork-necessary q pp a n k n≥1 pk
    h2′ : pw P (suc k) ∣ ((R + + N * a N) - g n)
    h2′ = subst (pw P (suc k) ∣_) (E.cong₂ _-_ (ghost-top a N) ih) h2
    h4 : pw P (suc k) ∣ (+ N * a N)
    h4 = ∣m⇒∣m*n (a N) (toℤ (*-monoʳ-∣ P pk))
    combo : pw P (suc k) ∣ (((g N - g n) - ((R + + N * a N) - g n)) + + N * a N)
    combo = ∣m∣n⇒∣m+n (∣m∣n⇒∣m-n h1 h2′) h4

------------------------------------------------------------------------
-- n ∣ g_n − R_n.

divisible : ∀ (g : ℕ → ℤ) → Dwork g → ∀ (a : ℕ → ℤ) (n : ℕ) → 1 ≤ n →
  (∀ m → 1 ≤ m → m < n → ghost a m ≡ g m) → + n ∣ (g n - sumZ n (term a n))
divisible g D a n n≥1 ih = ∣ᵤ⇒∣ (prime-powers⇒∣ n (ℤ.∣ Y ∣) n≥1 local)
  where
  Y : ℤ
  Y = g n - sumZ n (term a n)

  local : ∀ p e → Prime p → p ^ e ∣ₙ n → p ^ e ∣ₙ ℤ.∣ Y ∣
  local p zero pr _ = 1∣ _
  local p (suc k) pr (divides c eq) with prime≥2 p pr
  ... | q , refl = ∣⇒∣ᵤ (subst (λ z → pw P (suc k) ∣ (g z - sumZ z (term a z))) (sym n≡) step)
    where
    open PerPrime q pr
    n′ : ℕ
    n′ = c ℕ.* P ^ k
    n≡ : n ≡ P ℕ.* n′
    n≡ = trans eq (swap c P (P ^ k))
    n′≥1 : 1 ≤ n′
    n′≥1 = NP.n≢0⇒n>0 (λ z → NP.<⇒≢ n≥1 (sym (trans n≡ (trans (cong (P ℕ.*_) z) (NP.*-zeroʳ P)))))
    instance _ = ℕ.>-nonZero n′≥1
    n′<n : n′ < n
    n′<n = subst (n′ <_) (trans (NP.*-comm n′ P) (sym n≡)) (NP.m<m*n n′ P (s≤s (s≤s z≤n)))
    step = prime-step g a n′ k n′≥1 (n∣m*n c) (D P k n′ pr n′≥1 (n∣m*n c)) (ih n′ n′≥1 n′<n)

------------------------------------------------------------------------
-- Recursive construction.

-- Overwrite the entry n.
upd : (ℕ → ℤ) → ℕ → ℤ → ℕ → ℤ
upd a n x d with d NP.≟ n
... | yes _ = x
... | no _ = a d

upd-same : ∀ a n x → upd a n x n ≡ x
upd-same a n x with n NP.≟ n
... | yes _ = refl
... | no ¬n = ⊥-elim (¬n refl)

upd-other : ∀ a n x d → d ≢ n → upd a n x d ≡ a d
upd-other a n x d d≢n with d NP.≟ n
... | yes d≡n = ⊥-elim (d≢n d≡n)
... | no _ = refl

-- A sequence solving the ghost equations g_m = ghost a m for 1 ≤ m ≤ N.
Stage : (ℕ → ℤ) → ℕ → Set
Stage g N = Σ[ a ∈ (ℕ → ℤ) ] (∀ m → 1 ≤ m → m ≤ N → ghost a m ≡ g m)

module Construct (g : ℕ → ℤ) (D : Dwork g) where
  private
    r2 : ∀ G R x n → G - R ≡ x * n → R + n * x ≡ G
    r2 G R x n h = trans (trans (cong (λ t → R + t) (ZP.*-comm n x)) (cong (λ t → R + t) (sym h))) (cancel G R)
      where cancel : ∀ G R → R + (G - R) ≡ G
            cancel = solve-∀

  witness : ∀ N (s : Stage g N) → Σ[ x ∈ ℤ ] (g (suc N) - sumZ (suc N) (term (proj₁ s) (suc N)) ≡ x * + suc N)
  witness N (a , inv) with divisible g D a (suc N) (s≤s z≤n) (λ m 1≤m m<n → inv m 1≤m (NP.≤-pred m<n))
  ... | divides x eq = x , eq

  extend : ∀ N → Stage g N → Stage g (suc N)
  extend N s@(a , inv) = a′ , inv′
    where
    x : ℤ
    x = proj₁ (witness N s)
    a′ : ℕ → ℤ
    a′ = upd a (suc N) x
    keep : ∀ d → d ≤ N → a′ d ≡ a d
    keep d d≤N = upd-other a (suc N) x d (λ d≡ → NP.<⇒≢ (s≤s d≤N) d≡)
    inv′ : ∀ m → 1 ≤ m → m ≤ suc N → ghost a′ m ≡ g m
    inv′ m 1≤m m≤n with NP.m≤n⇒m<n∨m≡n m≤n
    ... | inj₁ (s≤s m≤N) = trans (sumZ-cong (suc m) (λ d d<sm → term-ext a′ a m d (λ _ → keep d (NP.≤-trans (NP.≤-pred d<sm) m≤N)))) (inv m 1≤m m≤N)
    ... | inj₂ refl = trans (ghost-top a′ (suc N))
          (trans (E.cong₂ _+_ (sumZ-cong (suc N) (λ d d<n → term-ext a′ a (suc N) d (λ _ → keep d (NP.≤-pred d<n)))) (cong (λ y → + suc N * y) (upd-same a (suc N) x)))
            (r2 (g (suc N)) (sumZ (suc N) (term a (suc N))) x (+ suc N) (proj₂ (witness N s))))

  build : ∀ N → Stage g N
  build zero = (λ _ → + 0) , (λ m 1≤m m≤0 → ⊥-elim (NP.<⇒≱ 1≤m m≤0))
  build (suc N) = extend N (build N)

  stage : ℕ → ℕ → ℤ
  stage N = proj₁ (build N)

  -- Stage N+1 agrees with stage N on indices ≤ N.
  agree : ∀ N d → d ≤ N → stage (suc N) d ≡ stage N d
  agree N d d≤N = upd-other (stage N) (suc N) _ d (λ d≡ → NP.<⇒≢ (s≤s d≤N) d≡)

  -- Hence entry d is fixed from stage d on (`coherent`).
  fixed : ∀ d k → stage (d ℕ.+ k) d ≡ stage d d
  fixed d zero = cong (λ N → stage N d) (NP.+-identityʳ d)
  fixed d (suc k) = trans (cong (λ N → stage N d) (NP.+-suc d k)) (trans (agree (d ℕ.+ k) d (NP.m≤m+n d k)) (fixed d k))

  coherent : ∀ d N → d ≤ N → stage N d ≡ stage d d
  coherent d N d≤N with NP.m≤n⇒∃[o]m+o≡n d≤N
  ... | k , refl = fixed d k

  -- The diagonal sequence.
  solution : ℕ → ℤ
  solution n = stage n n

  solution-ghost : ∀ n → 1 ≤ n → ghost solution n ≡ g n
  solution-ghost n n≥1 = trans (sumZ-cong (suc n) (λ d d<sn → term-ext solution (stage n) n d (λ _ → sym (coherent d n (NP.≤-pred d<sn))))) (proj₂ (build n) n n≥1 NP.≤-refl)

-- Dwork's lemma for big Witt vectors over ℤ: a sequence is a ghost sequence of a unique integer sequence
-- exactly when it satisfies the Dwork congruences.
dwork-construct : ∀ g → Dwork g →
  Σ[ a ∈ (ℕ → ℤ) ] ((∀ n → 1 ≤ n → ghost a n ≡ g n) × (∀ b → (∀ n → 1 ≤ n → ghost b n ≡ g n) → ∀ n → 1 ≤ n → b n ≡ a n))
dwork-construct g D = solution , solution-ghost , (λ b hb → ghost-injective b solution (λ n n≥1 → trans (hb n n≥1) (sym (solution-ghost n n≥1))))
  where open Construct g D
