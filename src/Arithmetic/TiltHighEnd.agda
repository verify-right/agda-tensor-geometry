{-# OPTIONS --safe --without-K #-}
-- Upper endpoint of the tilt search (Lemma 15 (b), lower bound on μ):
-- if every mode i < M satisfies 3·v_i ≤ 5·u_i (true when the tilt x = a/b
-- has x^{d_i} ≥ 3/5, by Bernoulli's inequality (1−ε)^d ≥ 1−dε), then the
-- first M modes alone give
--   8·A ≥ 3·(Σ_{i<M} d_i)·Z = 3 M² Z,      and this persists for N ≥ M modes.
-- Bernoulli in cleared form: with b = a + q,   b·b^n ≤ b·a^n + n q b^n.
module Arithmetic.TiltHighEnd where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as ℕ
import Data.Nat.Tactic.RingSolver as ℕ
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.TiltModes

------------------------------------------------------------------------
-- Exponents: x·(x²)^i = x^(2i+1)

en : ℕ → ℕ
en zero    = 1
en (suc i) = suc (suc (en i))

mode-pw : ∀ x i → x * pw (x * x) i ≡ pw x (en i)
mode-pw x zero    = refl
mode-pw x (suc i) =
  trans (e x (pw (x * x) i)) (cong (λ t → x * (x * t)) (mode-pw x i))
  where
  e : ∀ x P → x * ((x * x) * P) ≡ x * (x * (x * P))
  e = solve-∀

dd≡en : ∀ i → dd i ≡ + en i
dd≡en zero    = refl
dd≡en (suc i) = trans (cong (_+ + 2) (dd≡en i)) (ℤ.+-comm (+ en i) (+ 2))

------------------------------------------------------------------------
-- Bernoulli

0≤n : ∀ n → 0ℤ ≤ + n
0≤n n = +≤+ z≤n

≤+ʳ : ∀ {x y} → 0ℤ ≤ y → x ≤ x + y
≤+ʳ {x} {y} py = drop-rem {y = y} refl py

bern : ∀ {a q b} → 0ℤ ≤ a → 0ℤ ≤ q → a + q ≡ b → ∀ n →
  b * pw b n ≤ b * pw a n + (+ n * q) * pw b n
bern {a} {q} pa pq refl zero    = ≤+ʳ (0≤* (0≤* (0≤n 0) pq) (0≤n 1))
bern {a} {q} pa pq refl (suc n) =
  drop-rem {y = a * (b * P + (+ n * q) * Q - b * Q) + + n * q * q * Q} (e a q P Q (+ n)) nn
  where
  b = a + q
  P = pw a n
  Q = pw (a + q) n
  pQ = 0≤pw (0≤+ pa pq) n
  nn : 0ℤ ≤ a * (b * P + (+ n * q) * Q - b * Q) + + n * q * q * Q
  nn = 0≤+ (0≤* pa (ℤ.i≤j⇒0≤j-i (bern pa pq refl n)))
           (0≤* (0≤* (0≤* (0≤n n) pq) pq) pQ)
  e : ∀ a q P Q n →
      (a + q) * ((a + q) * Q) + (a * (((a + q) * P + (n * q) * Q) - (a + q) * Q) + n * q * q * Q)
      ≡ (a + q) * (a * P) + ((+ 1 + n) * q) * ((a + q) * Q)
  e = solve-∀

-- 3·b^n ≤ 4·a^n  when 4 n q ≤ b
modeOK : ∀ {a q b} → 0ℤ ≤ a → 0ℤ ≤ q → + 1 ≤ b → a + q ≡ b → ∀ n → + 4 * + n * q ≤ b →
  + 3 * pw b n ≤ + 4 * pw a n
modeOK {a} {q} {b} pa pq pb eq n hq =
  cancelʳ _ _ pb (drop-rem {y = + 4 * (b * P + (+ n * q) * Q - b * Q) + (b - + 4 * + n * q) * Q}
                    (e b P Q (+ n) q) nn)
  where
  P = pw a n
  Q = pw b n
  pQ : 0ℤ ≤ Q
  pQ = 0≤pw (0≤1 pb) n
  nn : 0ℤ ≤ + 4 * (b * P + (+ n * q) * Q - b * Q) + (b - + 4 * + n * q) * Q
  nn = 0≤+ (0≤* (0≤n 4) (ℤ.i≤j⇒0≤j-i (bern pa pq eq n)))
           (0≤* (ℤ.i≤j⇒0≤j-i hq) pQ)
  e : ∀ b P Q n q →
      + 3 * Q * b + (+ 4 * (b * P + (n * q) * Q - b * Q) + (b - + 4 * n * q) * Q) ≡ + 4 * P * b
  e = solve-∀

------------------------------------------------------------------------
-- Σ_{i<N} d_i = N²

sg : ℕ → ℤ
sg zero    = 0ℤ
sg (suc N) = sg N + dd N

sg-sq : ∀ N → sg N ≡ + (N *ℕ N)
sg-sq zero    = refl
sg-sq (suc N) = trans (cong₂ _+_ (sg-sq N) (dd≡en N)) (cong +_ (ℕ-id N (en≡ N)))
  where
  ℕ-solve : ∀ N → N *ℕ N +ℕ suc (N +ℕ N) ≡ suc N *ℕ suc N
  ℕ-solve = ℕ.solve-∀
  ℕ-id : ∀ N {e} → e ≡ suc (N +ℕ N) → N *ℕ N +ℕ e ≡ suc N *ℕ suc N
  ℕ-id N refl = ℕ-solve N
  en≡ : ∀ i → en i ≡ suc (i +ℕ i)
  en≡ zero    = refl
  en≡ (suc i) = cong suc (trans (cong suc (en≡ i)) (cong suc (sym (ℕ.+-suc i i))))

------------------------------------------------------------------------
-- Lower bound on A from the first M modes

lowStep : ∀ {d u v Z A g} → 0ℤ ≤ d → 0ℤ ≤ u → 0ℤ ≤ v → 0ℤ ≤ Z →
  + 3 * v ≤ + 5 * u → (+ 3 * g) * Z ≤ + 8 * A →
  (+ 3 * (g + d)) * ((u + v) * Z) ≤ + 8 * (d * u * Z + (u + v) * A)
lowStep {d} {u} {v} {Z} {A} {g} pd pu pv pZ hv IH =
  drop-rem {y = Z * d * (+ 5 * u - + 3 * v) + (u + v) * (+ 8 * A - (+ 3 * g) * Z)} (e d u v Z A g) nn
  where
  nn : 0ℤ ≤ Z * d * (+ 5 * u - + 3 * v) + (u + v) * (+ 8 * A - (+ 3 * g) * Z)
  nn = 0≤+ (0≤* (0≤* pZ pd) (ℤ.i≤j⇒0≤j-i hv)) (0≤* (0≤+ pu pv) (ℤ.i≤j⇒0≤j-i IH))
  e : ∀ d u v Z A g →
      (+ 3 * (g + d)) * ((u + v) * Z)
      + (Z * d * (+ 5 * u - + 3 * v) + (u + v) * (+ 8 * A - (+ 3 * g) * Z))
      ≡ + 8 * (d * u * Z + (u + v) * A)
  e = solve-∀

lowerA₁ : ∀ {a b} M → 0ℤ ≤ a → + 1 ≤ b →
  (∀ i → suc i ≤ℕ M → + 3 * (b * pw (b * b) i) ≤ + 5 * (a * pw (a * a) i)) →
  ∀ N → N ≤ℕ M → (+ 3 * sg N) * ZZ a b N ≤ + 8 * AA a b N
lowerA₁ M pa pb ok zero    le = ℤ.≤-refl
lowerA₁ M pa pb ok (suc N) le =
  lowStep {g = sg N} (dd≥0 N) (0≤mode pa N) (0≤1 (1≤mode pb N)) (0≤1 (1≤ZZ pa pb N)) (ok N le)
          (lowerA₁ M pa pb ok N (ℕ.<⇒≤ le))

-- more modes keep the bound (the extra terms of A are ≥ 0)
lowerA₂ : ∀ {a b c} N → 0ℤ ≤ a → + 1 ≤ b → 0ℤ ≤ c → c * ZZ a b N ≤ + 8 * AA a b N →
  ∀ K → c * ZZ a b (K +ℕ N) ≤ + 8 * AA a b (K +ℕ N)
lowerA₂ N pa pb pc h zero    = h
lowerA₂ {a} {b} {c} N pa pb pc h (suc K) =
  ℤ.≤-trans (ℤ.≤-reflexive (comm c (u + v) Z))
    (ℤ.≤-trans (mulˡ (0≤+ (0≤mode pa n) (0≤1 (1≤mode pb n))) (lowerA₂ N pa pb pc h K))
      (ℤ.≤-trans (ℤ.≤-reflexive (comm2 (u + v) (AA a b n)))
         (mulˡ (0≤n 8) (≤+ˡ (0≤* (0≤* (dd≥0 n) (0≤mode pa n)) (0≤1 (1≤ZZ pa pb n)))))))
  where
  n = K +ℕ N
  u = a * pw (a * a) n
  v = b * pw (b * b) n
  Z = ZZ a b n
  comm : ∀ c x z → c * (x * z) ≡ x * (c * z)
  comm = solve-∀
  comm2 : ∀ x A → x * (+ 8 * A) ≡ + 8 * (x * A)
  comm2 = solve-∀
  ≤+ˡ : ∀ {x y} → 0ℤ ≤ x → y ≤ x + y
  ≤+ˡ {x} {y} px = drop-rem {y = x} (ℤ.+-comm y x) px

-- Lemma 15 (b), upper endpoint: with b = a + q, (M)² = 4b and 8 M q ≤ b,
-- 12·b·Z ≤ 8·A for every N ≥ M.
highEnd : ∀ {a q b} M K → 0ℤ ≤ a → 0ℤ ≤ q → + 1 ≤ b → a + q ≡ b →
  + M * + M ≡ + 4 * b → + 8 * + M * q ≤ b →
  + 12 * b * ZZ a b (K +ℕ M) ≤ + 8 * AA a b (K +ℕ M)
highEnd {a} {q} {b} M K pa pq pb eq MM hq =
  lowerA₂ M pa pb (0≤* (0≤n 12) (0≤1 pb))
    (ℤ.≤-trans (ℤ.≤-reflexive (cong (λ t → t * ZZ a b M) (sym c12)))
               (lowerA₁ M pa pb ok M ℕ.≤-refl)) K
  where
  c12 : + 3 * sg M ≡ + 12 * b
  c12 = trans (cong (+ 3 *_) (trans (sg-sq M) (ℤ.pos-* M M)))
              (trans (cong (+ 3 *_) MM) (e b))
    where
    e : ∀ b → + 3 * (+ 4 * b) ≡ + 12 * b
    e = solve-∀
  -- 4·n·q ≤ b for n = 2i+1 ≤ 2M
  hq4 : ∀ i → suc i ≤ℕ M → + 4 * + en i * q ≤ b
  hq4 i lt = ℤ.≤-trans (mulʳ pq (mulˡ (0≤n 4) (+≤+ (en≤ i lt))))
               (ℤ.≤-trans (ℤ.≤-reflexive (e (+ M) q)) hq)
    where
    e : ∀ x q → + 4 * (x + x) * q ≡ + 8 * x * q
    e = solve-∀
    en≤ : ∀ i → suc i ≤ℕ M → en i ≤ℕ M +ℕ M
    en≤ i lt = ℕ.≤-trans (en-suc i) (ℕ.+-mono-≤ lt lt)
      where
      en-suc : ∀ i → en i ≤ℕ suc i +ℕ suc i
      en-suc zero    = s≤s z≤n
      en-suc (suc i) = s≤s (s≤s (ℕ.≤-trans (en-suc i) (ℕ.≤-reflexive (sym (ℕ.+-suc i (suc i))))))
  ok : ∀ i → suc i ≤ℕ M → + 3 * (b * pw (b * b) i) ≤ + 5 * (a * pw (a * a) i)
  ok i lt = ℤ.≤-trans (ℤ.≤-reflexive (cong (+ 3 *_) (mode-pw b i)))
             (ℤ.≤-trans (modeOK pa pq pb eq (en i) (hq4 i lt))
               (ℤ.≤-trans (le45 (0≤pw pa (en i)))
                 (ℤ.≤-reflexive (cong (+ 5 *_) (sym (mode-pw a i))))))
    where
    le45 : ∀ {P} → 0ℤ ≤ P → + 4 * P ≤ + 5 * P
    le45 {P} pP = drop-rem {y = P} (e P) pP
      where
      e : ∀ P → + 4 * P + P ≡ + 5 * P
      e = solve-∀
