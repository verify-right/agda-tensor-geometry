{-# OPTIONS --safe --without-K #-}
-- Reindexing of the range sum S_n f = f 0 + … + f (n-1) by a bijection of {0,…,n-1}.
--
-- Statement (`reindex`): if σ, τ are mutually inverse maps of {0,…,n-1} to itself (`Bij n σ τ`), then
-- S_n (f ∘ σ) = S_n f for every f : ℕ → ℤ.
-- Proof, by induction on n. Put a = σ n and ρ = (a n) ∘ σ. Then ρ fixes n, so ρ restricts to a bijection of
-- {0,…,n-1}, and S_{n+1}(f ∘ σ) = f a + S_n((f ∘ (a n)) ∘ ρ) = f a + S_n(f ∘ (a n)) by induction. The remaining
-- identity f a + S_n(f ∘ (a n)) = f n + S_n f is the swap lemma `swap` (a < n ≤ c): exchanging the values at the
-- two points a and c changes the sum S_n f only through the terms f a and f c.
-- This is the elementary instance of the invariance of finite sums under permutations
-- (Algebra.Properties.CommutativeMonoid.Sum.sum-permute in the Agda standard library), stated for ℕ-indexed
-- functions so that no Fin-valued permutation has to be built.
module Arithmetic.RangeSumReindex where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z<s; s<s; s≤s)
open import Data.Nat.Properties using (<⇒≢; <-irrefl; n<1+n; <⇒≤; ≤-refl; m≤n⇒m<n∨m≡n; _≟_; <-trans; ≤-pred)
open import Data.Integer.Base using (ℤ; +_; _+_)
open import Data.Integer.Solver
open +-*-Solver
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality
open import Arithmetic.JucysMurphyRecursion using (tr)

S : ℕ → (ℕ → ℤ) → ℤ
S zero f = + 0
S (suc n) f = f n + S n f

S-cong : ∀ n {f g : ℕ → ℤ} → (∀ k → k < n → f k ≡ g k) → S n f ≡ S n g
S-cong zero e = refl
S-cong (suc n) e = cong₂ _+_ (e n (n<1+n n)) (S-cong n (λ k k<n → e k (<-trans k<n (n<1+n n))))

------------------------------------------------------------------------
-- The transposition (a b) by cases

tr-spec : ∀ a b x → (x ≡ a × tr a b x ≡ b) ⊎ ((x ≢ a × x ≡ b) × tr a b x ≡ a) ⊎ ((x ≢ a × x ≢ b) × tr a b x ≡ x)
tr-spec a b x with x ≟ a
... | yes e = inj₁ (e , refl)
... | no x≢a with x ≟ b
...   | yes e = inj₂ (inj₁ ((x≢a , e) , refl))
...   | no x≢b = inj₂ (inj₂ ((x≢a , x≢b) , refl))

-- (a b) is an involution (identity when a = b)
tr-inv : ∀ a b x → tr a b (tr a b x) ≡ x
tr-inv a b x = go (tr-spec a b x)
  where
  go : (x ≡ a × tr a b x ≡ b) ⊎ ((x ≢ a × x ≡ b) × tr a b x ≡ a) ⊎ ((x ≢ a × x ≢ b) × tr a b x ≡ x) →
       tr a b (tr a b x) ≡ x
  go (inj₁ (ex , t)) = trans (cong (tr a b) t) (g1 (tr-spec a b b))
    where
    g1 : (b ≡ a × tr a b b ≡ b) ⊎ ((b ≢ a × b ≡ b) × tr a b b ≡ a) ⊎ ((b ≢ a × b ≢ b) × tr a b b ≡ b) → tr a b b ≡ x
    g1 (inj₁ (eb , r)) = trans r (trans eb (sym ex))
    g1 (inj₂ (inj₁ (_ , r))) = trans r (sym ex)
    g1 (inj₂ (inj₂ ((_ , b≢b) , _))) = ⊥-elim (b≢b refl)
  go (inj₂ (inj₁ ((_ , ex) , t))) = trans (cong (tr a b) t) (g2 (tr-spec a b a))
    where
    g2 : (a ≡ a × tr a b a ≡ b) ⊎ ((a ≢ a × a ≡ b) × tr a b a ≡ a) ⊎ ((a ≢ a × a ≢ b) × tr a b a ≡ a) → tr a b a ≡ x
    g2 (inj₁ (_ , r)) = trans r (sym ex)
    g2 (inj₂ (inj₁ ((a≢a , _) , _))) = ⊥-elim (a≢a refl)
    g2 (inj₂ (inj₂ ((a≢a , _) , _))) = ⊥-elim (a≢a refl)
  go (inj₂ (inj₂ (_ , t))) = trans (cong (tr a b) t) t

private
  lt-or-eq : ∀ {x n} → x < suc n → x < n ⊎ x ≡ n
  lt-or-eq (s≤s h) = m≤n⇒m<n∨m≡n h

------------------------------------------------------------------------
-- Mutually inverse self-maps of {0,…,n-1}

record Bij (n : ℕ) (σ τ : ℕ → ℕ) : Set where
  field
    σ< : ∀ x → x < n → σ x < n
    τ< : ∀ x → x < n → τ x < n
    στ : ∀ x → x < n → σ (τ x) ≡ x
    τσ : ∀ x → x < n → τ (σ x) ≡ x

open Bij

-- (a n) is a bijection of {0,…,n} for a ≤ n
tr-bij : ∀ a n → a < suc n → Bij (suc n) (tr a n) (tr a n)
tr-bij a n a<sn = record { σ< = bd ; τ< = bd ; στ = λ x _ → tr-inv a n x ; τσ = λ x _ → tr-inv a n x }
  where
  bd : ∀ x → x < suc n → tr a n x < suc n
  bd x x<sn with tr-spec a n x
  ... | inj₁ (_ , t) = subst (_< suc n) (sym t) (n<1+n n)
  ... | inj₂ (inj₁ (_ , t)) = subst (_< suc n) (sym t) a<sn
  ... | inj₂ (inj₂ (_ , t)) = subst (_< suc n) (sym t) x<sn

bij-comp : ∀ {n σ τ σ' τ'} → Bij n σ τ → Bij n σ' τ' → Bij n (λ x → σ' (σ x)) (λ x → τ (τ' x))
bij-comp {σ = σ} {τ} {σ'} {τ'} p q = record
  { σ< = λ x h → σ< q _ (σ< p x h)
  ; τ< = λ x h → τ< p _ (τ< q x h)
  ; στ = λ x h → trans (cong σ' (στ p _ (τ< q x h))) (στ q x h)
  ; τσ = λ x h → trans (cong τ (τσ q _ (σ< p x h))) (τσ p x h)
  }

-- a bijection of {0,…,n} fixing n restricts to one of {0,…,n-1}
bij-restrict : ∀ {n σ τ} → Bij (suc n) σ τ → σ n ≡ n → Bij n σ τ
bij-restrict {n} {σ} {τ} p fx = record
  { σ< = ne σ τ (σ< p) (τσ p) τn
  ; τ< = ne τ σ (τ< p) (στ p) fx
  ; στ = λ x h → στ p x (<-trans h (n<1+n n))
  ; τσ = λ x h → τσ p x (<-trans h (n<1+n n))
  }
  where
  τn : τ n ≡ n
  τn = trans (cong τ (sym fx)) (τσ p n (n<1+n n))
  ne : ∀ (f g : ℕ → ℕ) → (∀ x → x < suc n → f x < suc n) → (∀ x → x < suc n → g (f x) ≡ x) → g n ≡ n →
       ∀ x → x < n → f x < n
  ne f g f< gf gn x x<n with lt-or-eq (f< x (<-trans x<n (n<1+n n)))
  ... | inj₁ lt = lt
  ... | inj₂ e = ⊥-elim (<⇒≢ x<n (trans (sym (gf x (<-trans x<n (n<1+n n)))) (trans (cong g e) gn)))

------------------------------------------------------------------------
-- Swap lemma and reindexing

tr-at : ∀ a b → tr a b a ≡ b
tr-at a b with tr-spec a b a
... | inj₁ (_ , t) = t
... | inj₂ (inj₁ ((a≢a , _) , _)) = ⊥-elim (a≢a refl)
... | inj₂ (inj₂ ((a≢a , _) , _)) = ⊥-elim (a≢a refl)

tr-end : ∀ a b → tr a b b ≡ a
tr-end a b with tr-spec a b b
... | inj₁ (e , t) = trans t e
... | inj₂ (inj₁ (_ , t)) = t
... | inj₂ (inj₂ ((_ , b≢b) , _)) = ⊥-elim (b≢b refl)

tr-away : ∀ a b x → x ≢ a → x ≢ b → tr a b x ≡ x
tr-away a b x x≢a x≢b with tr-spec a b x
... | inj₁ (e , _) = ⊥-elim (x≢a e)
... | inj₂ (inj₁ ((_ , e) , _)) = ⊥-elim (x≢b e)
... | inj₂ (inj₂ (_ , t)) = t

-- exchanging the values at a < r ≤ c: S_r (f ∘ (a c)) + f a = S_r f + f c
swap : ∀ r a c (f : ℕ → ℤ) → a < r → r ≤ c → S r (λ k → f (tr a c k)) + f a ≡ S r f + f c
swap (suc q) a c f a<r q<c with lt-or-eq a<r
... | inj₂ a≡q =
  trans (cong₂ _+_ (cong₂ _+_ (cong f (trans (cong (tr a c) (sym a≡q)) (tr-at a c))) (S-cong q away)) (cong f a≡q))
    (solve 3 (λ x y z → (x :+ y) :+ z := (z :+ y) :+ x) refl (f c) (S q f) (f q))
  where
  away : ∀ k → k < q → f (tr a c k) ≡ f k
  away k k<q = cong f (tr-away a c k (λ e → <⇒≢ k<q (trans e a≡q)) (λ e → <⇒≢ (<-trans k<q q<c) e))
... | inj₁ a<q =
  trans (cong (λ z → f z + S q (λ k → f (tr a c k)) + f a) (tr-away a c q (λ e → <⇒≢ a<q (sym e)) (<⇒≢ q<c)))
    (trans (solve 3 (λ x y z → (x :+ y) :+ z := x :+ (y :+ z)) refl (f q) (S q (λ k → f (tr a c k))) (f a))
      (trans (cong (λ z → f q + z) (swap q a c f a<q (<⇒≤ q<c)))
        (solve 3 (λ x y z → x :+ (y :+ z) := (x :+ y) :+ z) refl (f q) (S q f) (f c))))

-- S_n (f ∘ σ) = S_n f for a bijection σ of {0,…,n-1}
reindex : ∀ n {σ τ} → Bij n σ τ → ∀ (f : ℕ → ℤ) → S n (λ k → f (σ k)) ≡ S n f
reindex zero p f = refl
reindex (suc n) {σ} {τ} p f with σ n ≟ n
... | yes e = cong₂ _+_ (cong f e) (reindex n (bij-restrict p e) f)
... | no a≢n = trans (cong (λ z → f a + z) (S-cong n (λ k k<n → cong f (sym (tr-inv a n (σ k))))))
    (trans (cong (λ z → f a + z) (reindex n (bij-restrict q ρn) (λ k → f (tr a n k))))
      swap-step)
  where
  a : ℕ
  a = σ n
  a<sn : a < suc n
  a<sn = σ< p n (n<1+n n)
  a<n : a < n
  a<n with lt-or-eq a<sn
  ... | inj₁ lt = lt
  ... | inj₂ e = ⊥-elim (a≢n e)
  q : Bij (suc n) (λ x → tr a n (σ x)) (λ x → τ (tr a n x))
  q = bij-comp p (tr-bij a n a<sn)
  ρn : tr a n (σ n) ≡ n
  ρn = tr-at a n
  swap-step : f a + S n (λ k → f (tr a n k)) ≡ f n + S n f
  swap-step = trans (+-comm' (f a) _)
    (trans (swap n a n f a<n ≤-refl) (+-comm' (S n f) (f n)))
    where +-comm' : ∀ x y → x + y ≡ y + x
          +-comm' x y = solve 2 (λ u v → u :+ v := v :+ u) refl x y
