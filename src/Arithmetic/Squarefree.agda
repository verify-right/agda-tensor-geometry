{-# OPTIONS --safe --without-K #-}
-- Squarefree part of a positive integer.
--
-- Every n > 0 factors as n = k² s with s squarefree (`decomp`, computed by
-- trial search), and s is determined by n (`sqfree-unique`): if a² s = b² t
-- with s, t squarefree and a, b > 0 then s = t. Hence sf (k² m) = sf m
-- (`sf-square`).
--
-- Uniqueness: cancel g = gcd a b so that a, b are coprime; then a ∣ b² t
-- gives a ∣ t twice, hence a² ∣ t, hence a = 1 as t is squarefree; likewise
-- b = 1. Reference: Hardy and Wright, An Introduction to the Theory of
-- Numbers, Section 12.4 (every n is a² b with b squarefree).
module Arithmetic.Squarefree where

open import Data.Nat.Base using (z≤n; ℕ; zero; suc; _+_; _*_; _<_; _≤_; z<s; s≤s; NonZero; ≢-nonZero)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor; coprime-/gcd)
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; ∣-refl; ∣-trans; ∣⇒≤; ∣1⇒≡1; 0∣⇒≡0)
open import Data.Nat.DivMod using (_/_; m/n*n≡m)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Induction using (<-rec; <-wellFounded)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (any?; toℕ-fromℕ<)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Relation.Binary.PropositionalEquality

SqFree : ℕ → Set
SqFree n = ∀ k → k * k ∣ n → k ≡ 1

∣-elim : ∀ {m n} → m ∣ n → ∃ λ q → n ≡ q * m
∣-elim (divides q e) = q , e

private
  r1 : ∀ a b s t → a * a * s ≡ b * b * t → b * (b * t) ≡ (a * s) * a
  r1 a b s t eq = trans (sym (*-assoc b b t)) (trans (sym eq) (lem a s))
    where lem : ∀ a s → a * a * s ≡ (a * s) * a
          lem = solve-∀
  r2 : ∀ a b s u → a ≢ 0 → a * a * s ≡ b * b * (u * a) → a * s ≡ b * (b * u)
  r2 a b s u a≢0 eq = let instance _ = ≢-nonZero a≢0 in *-cancelˡ-≡ (a * s) (b * (b * u)) a (trans (lem₁ a s) (trans eq (lem₂ b u a)))
    where lem₁ : ∀ a s → a * (a * s) ≡ a * a * s
          lem₁ = solve-∀
          lem₂ : ∀ b u a → b * b * (u * a) ≡ a * (b * (b * u))
          lem₂ = solve-∀

-- a² s = b² t with a, b coprime, a ≠ 0 and t squarefree forces a = 1.
coprime-sq : ∀ {a b s t} → a ≢ 0 → Coprime a b → SqFree t →
  a * a * s ≡ b * b * t → a ≡ 1
coprime-sq {a} {b} {s} {t} a≢0 cop sf eq = sf a (divides w t≡)
  where
  instance _ = ≢-nonZero a≢0
  a∣t : a ∣ t
  a∣t = coprime-divisor cop (coprime-divisor cop (divides (a * s) (r1 a b s t eq)))
  u : ℕ
  u = proj₁ (∣-elim a∣t)
  tu : t ≡ u * a
  tu = proj₂ (∣-elim a∣t)
  eq2 : a * s ≡ b * (b * u)
  eq2 = r2 a b s u a≢0 (trans eq (cong (b * b *_) tu))
  a∣u : a ∣ u
  a∣u = coprime-divisor cop (coprime-divisor cop (divides s (trans (sym eq2) (*-comm a s))))
  w : ℕ
  w = proj₁ (∣-elim a∣u)
  t≡ : t ≡ w * (a * a)
  t≡ = trans tu (trans (cong (_* a) (proj₂ (∣-elim a∣u))) (lem w a))
    where lem : ∀ w a → w * a * a ≡ w * (a * a)
          lem = solve-∀

-- Uniqueness of the squarefree part.
sqfree-unique : ∀ {s t a b} → SqFree s → SqFree t → a ≢ 0 → b ≢ 0 →
  a * a * s ≡ b * b * t → s ≡ t
sqfree-unique {s} {t} {a} {b} sfs sft a≢0 b≢0 eq =
  trans (sym (*-identityˡ s)) (trans (sym (cong (_* s) (*-identityˡ 1))) (trans (subst₂ (λ x y → x * x * s ≡ y * y * t) a'≡1 b'≡1 (cancel big)) (trans (cong (_* t) (*-identityˡ 1)) (*-identityˡ t))))
  where
  g = gcd a b
  g≢0 : g ≢ 0
  g≢0 = gcd[m,n]≢0 a b (inj₁ a≢0)
  instance _ = ≢-nonZero g≢0
  a' = a / g
  b' = b / g
  ga : a' * g ≡ a
  ga = m/n*n≡m (gcd[m,n]∣m a b)
  gb : b' * g ≡ b
  gb = m/n*n≡m (gcd[m,n]∣n a b)
  cop : Coprime a' b'
  cop = coprime-/gcd a b
  a'≢0 : a' ≢ 0
  a'≢0 z = a≢0 (trans (sym ga) (cong (_* g) z))
  b'≢0 : b' ≢ 0
  b'≢0 z = b≢0 (trans (sym gb) (cong (_* g) z))
  big : g * g * (a' * a' * s) ≡ g * g * (b' * b' * t)
  big = trans (e1 a' g s) (trans (cong₂ (λ x y → x * x * s) ga ga) (trans eq (trans (cong₂ (λ x y → x * x * t) (sym gb) (sym gb)) (sym (e1 b' g t)))))
    where e1 : ∀ a g s → g * g * (a * a * s) ≡ a * g * (a * g) * s
          e1 = solve-∀
  cancel : g * g * (a' * a' * s) ≡ g * g * (b' * b' * t) → a' * a' * s ≡ b' * b' * t
  cancel = *-cancelˡ-≡ _ _ (g * g) where instance _ = m*n≢0 g g
  a'≡1 : a' ≡ 1
  a'≡1 = coprime-sq a'≢0 cop sft (cancel big)
  b'≡1 : b' ≡ 1
  b'≡1 = coprime-sq b'≢0 (Data.Nat.Coprimality.sym cop) sfs (sym (cancel big))

-- Existence: n = k² s with s squarefree, by strong induction and trial search.
record Decomp (n : ℕ) : Set where
  constructor decomp-of
  field
    root : ℕ
    free : ℕ
    factor : n ≡ root * root * free
    squarefree : SqFree free

private
  sq0 : ∀ x f → x ≡ 0 → x * x * f ≡ 0
  sq0 .0 f refl = refl

  sq≡0 : ∀ {k n} → k * k ∣ n → n ≢ 0 → k ≢ 0
  sq≡0 {zero} k∣n n≢0 refl = n≢0 (0∣⇒≡0 k∣n)
  sq≡0 {suc k} _ _ ()

  ge2 : ∀ k → k ≢ 0 → k ≢ 1 → 2 ≤ k
  ge2 zero z _ = ⊥-elim (z refl)
  ge2 (suc zero) _ o = ⊥-elim (o refl)
  ge2 (suc (suc k)) _ _ = s≤s (s≤s z≤n)

  search : ∀ n → Dec (∃ λ (i : Fin (suc n)) → (2 ≤ toℕ i) × (toℕ i * toℕ i ∣ n))
  search n = any? (λ i → (2 ≤? toℕ i) ×? (toℕ i * toℕ i ∣? n))

  step : ∀ n → n ≢ 0 → (∀ m → m < n → m ≢ 0 → Decomp m) → Decomp n
  step n n≢0 rec with search n
  ... | no ¬p = decomp-of 1 n (sym (*-identityˡ n)) (λ k k∣n → free-case k k∣n)
    where
    free-case : ∀ k → k * k ∣ n → k ≡ 1
    free-case k k∣n with k ≟ 1
    ... | yes k≡1 = k≡1
    ... | no k≢1 = ⊥-elim (¬p (fin , 2≤k , subst (λ x → x * x ∣ n) (sym (toℕ-fromℕ< k<n+1)) k∣n))
      where
      instance _ = ≢-nonZero n≢0
      k≢0 = sq≡0 k∣n n≢0
      k<n+1 : k < suc n
      k<n+1 = s≤s (≤-trans (m≤m*n k k {{≢-nonZero k≢0}}) (∣⇒≤ k∣n))
      2≤k : 2 ≤ toℕ (fromℕ< k<n+1)
      2≤k = subst (2 ≤_) (sym (toℕ-fromℕ< k<n+1)) (ge2 k k≢0 k≢1)
      fin = fromℕ< k<n+1
  ... | yes (i , 2≤k , divides m eq) = decomp-of (j * k) f fac sqf
    where
    k = toℕ i
    instance _ = ≢-nonZero n≢0
    m≢0 : m ≢ 0
    m≢0 z = n≢0 (trans eq (trans (cong (_* (k * k)) z) refl))
    instance _ = ≢-nonZero m≢0
    1<kk : 1 < k * k
    1<kk = ≤-trans (s≤s (s≤s z≤n)) (*-mono-≤ 2≤k (≤-trans (s≤s z≤n) 2≤k))
    m<n : m < n
    m<n = subst (m <_) (sym eq) (m<m*n m (k * k) 1<kk)
    D = rec m m<n m≢0
    j = Decomp.root D
    f = Decomp.free D
    sqf = Decomp.squarefree D
    fac : n ≡ j * k * (j * k) * f
    fac = trans eq (trans (cong (_* (k * k)) (Decomp.factor D)) (lem j f k))
      where lem : ∀ j f k → j * j * f * (k * k) ≡ j * k * (j * k) * f
            lem = solve-∀

decompose : ∀ n → n ≢ 0 → Decomp n
decompose = <-rec _ (λ n rec n≢0 → step n n≢0 (λ m m<n m≢0 → rec m<n m≢0))

-- The squarefree part.
sf : ∀ n → n ≢ 0 → ℕ
sf n n≢0 = Decomp.free (decompose n n≢0)

sf-squarefree : ∀ n (p : n ≢ 0) → SqFree (sf n p)
sf-squarefree n p = Decomp.squarefree (decompose n p)

-- n = k² sf n.
sf-factor : ∀ n (p : n ≢ 0) → n ≡ Decomp.root (decompose n p) * Decomp.root (decompose n p) * sf n p
sf-factor n p = Decomp.factor (decompose n p)

-- sf (k² m) = sf m.
sf-square : ∀ k m (p : k * k * m ≢ 0) (q : m ≢ 0) → sf (k * k * m) p ≡ sf m q
sf-square k m p q = sqfree-unique (sf-squarefree _ p) (sf-squarefree m q) a≢0 ka≢0 eq
  where
  D1 = decompose (k * k * m) p
  D2 = decompose m q
  a = Decomp.root D1
  b = Decomp.root D2
  a≢0 : a ≢ 0
  a≢0 z = p (trans (Decomp.factor D1) (sq0 a (Decomp.free D1) z))
  ka≢0 : k * b ≢ 0
  ka≢0 z = p (trans (cong (k * k *_) (Decomp.factor D2)) (trans (lem k b _) (sq0 (k * b) (Decomp.free D2) z)))
    where lem : ∀ k b f → k * k * (b * b * f) ≡ k * b * (k * b) * f
          lem = solve-∀
  eq : a * a * sf (k * k * m) p ≡ k * b * (k * b) * sf m q
  eq = trans (sym (Decomp.factor D1)) (trans (cong (k * k *_) (Decomp.factor D2)) (lem k b (sf m q)))
    where lem : ∀ k b f → k * k * (b * b * f) ≡ k * b * (k * b) * f
          lem = solve-∀
