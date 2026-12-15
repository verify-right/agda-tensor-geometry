{-# OPTIONS --safe --without-K #-}
-- Late ghost components modulo p^L depend only on the first L coordinates modulo p.
--
-- The m-th ghost component of a Witt vector x = (x₀, …, x_m) over ℤ is  w_m(x) = Σ_{i≤m} p^i · x_i^(p^(m−i)).
-- (1) Lifting congruence (`lift-pow`):  p^(j+1) ∣ a − b  ⇒  p^(j+2) ∣ a^p − b^p.
--     From (b+d)^p = b^p + p·b^(p−1)·d + d²·T (`binomial-remainder`): the middle term is divisible by p·p^(j+1),
--     the last by p^(2j+2).
-- (2) Iterating (`lift-iter`):  p ∣ a − b  ⇒  p^(k+1) ∣ a^(p^k) − b^(p^k).
-- (3) Lift independence (`ghost-lift`): if L ≤ m+1 and p ∣ x_i − y_i for all i < L, then p^L ∣ w_m(x) − w_m(y).
--     A term with i < L is divisible by p^i·p^(m−i+1) = p^(m+1), hence by p^L; a term with i ≥ L by p^i, hence by p^L.
-- The base p = n+1 is any natural number ≥ 1; primality is not used, and no Witt ring structure is needed.
-- Source: `OAI/NumberTheory/Beal/Jets/LateGhost.lean` (`late`, `late_trunc`); this module states and proves the
-- congruence on integer coordinates, which underlies the maps W p n (R/p) → R/p^n defined there.
module Arithmetic.GhostLift where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_; _∸_) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m+n; ∣-trans; ∣m⇒∣m*n; *-monoʳ-∣)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantValuation using (pw-+)
open import Finite.SumZ using (sumZ; sumZ-add; sumZ-scale)

zpow : ℤ → ℕ → ℤ
zpow a zero = + 1
zpow a (suc n) = a * zpow a n

pw-suc : ∀ p e → pw p (suc e) ≡ + p * pw p e
pw-suc p e = ZP.pos-* p (p ^ e)

------------------------------------------------------------------------
-- Binomial remainder

-- (b+d)^(n+1) = b^(n+1) + (n+1)·b^n·d + d²·T.
binomial-remainder : ∀ b d n → Σ ℤ λ T →
  zpow (b + d) (suc n) ≡ zpow b (suc n) + (+ suc n) * zpow b n * d + d * d * T
binomial-remainder b d zero = + 0 , base b d
  where
  base : ∀ b d → (b + d) * + 1 ≡ b * + 1 + + 1 * + 1 * d + d * d * + 0
  base = solve-∀
binomial-remainder b d (suc n) with binomial-remainder b d n
... | T , ih = (+ suc n) * zpow b n + T * (b + d) ,
  trans (cong ((b + d) *_) ih)
    (trans (step b d (zpow b n) (+ suc n) T)
      (cong (λ c → b * (b * zpow b n) + c * (b * zpow b n) * d + d * d * ((+ suc n) * zpow b n + T * (b + d)))
            (succ-coeff n)))
  where
  step : ∀ b d P c T → (b + d) * (b * P + c * P * d + d * d * T)
       ≡ b * (b * P) + (c + + 1) * (b * P) * d + d * d * (c * P + T * (b + d))
  step = solve-∀
  succ-coeff : ∀ n → (+ suc n) + + 1 ≡ + suc (suc n)
  succ-coeff n = cong (λ k → + suc k) (NP.+-comm n 1)

------------------------------------------------------------------------
-- Lifting congruence

private
  ringA : ∀ a b → b + (a - b) ≡ a
  ringA = solve-∀
  ringB : ∀ X c e → (X + c + e) - X ≡ c + e
  ringB = solve-∀
  finish : ∀ N B q W T → N * B * (q * (N * W)) + (q * (N * W)) * (q * (N * W)) * T
         ≡ (B * q + q * q * W * T) * (N * (N * W))
  finish = solve-∀

-- p^(j+1) ∣ a − b  ⇒  p^(j+2) ∣ a^p − b^p, for p = n+1.
lift-pow : ∀ n j a b → pw (suc n) (suc j) ∣ (a - b) →
  pw (suc n) (suc (suc j)) ∣ (zpow a (suc n) - zpow b (suc n))
lift-pow n j a b (divides q eq) with binomial-remainder b (a - b) n
... | T , bin = divides (zpow b n * q + q * q * pw (suc n) j * T) result
  where
  N = + suc n
  W = pw (suc n) j
  d = a - b
  eqd : d ≡ q * (N * W)
  eqd = trans eq (cong (q *_) (pw-suc (suc n) j))
  diff : zpow a (suc n) - zpow b (suc n) ≡ N * zpow b n * d + d * d * T
  diff = trans (cong (λ t → zpow t (suc n) - zpow b (suc n)) (sym (ringA a b)))
           (trans (cong (λ t → t - zpow b (suc n)) bin) (ringB (zpow b (suc n)) (N * zpow b n * d) (d * d * T)))
  result : zpow a (suc n) - zpow b (suc n)
         ≡ (zpow b n * q + q * q * W * T) * pw (suc n) (suc (suc j))
  result = trans diff
    (trans (cong (λ t → N * zpow b n * t + t * t * T) eqd)
      (trans (finish N (zpow b n) q W T)
        (cong ((zpow b n * q + q * q * W * T) *_) (sym (trans (pw-suc (suc n) (suc j)) (cong (N *_) (pw-suc (suc n) j)))))))

zpow-+ : ∀ a i j → zpow a (i ℕ.+ j) ≡ zpow a i * zpow a j
zpow-+ a zero j = sym (ZP.*-identityˡ (zpow a j))
zpow-+ a (suc i) j = trans (cong (a *_) (zpow-+ a i j)) (sym (ZP.*-assoc a (zpow a i) (zpow a j)))

-- (a^m)^k = a^(m·k).
zpow-zpow : ∀ a m k → zpow (zpow a m) k ≡ zpow a (m ℕ.* k)
zpow-zpow a m zero = cong (zpow a) (sym (NP.*-zeroʳ m))
zpow-zpow a m (suc k) = trans (cong (zpow a m *_) (zpow-zpow a m k))
  (trans (sym (zpow-+ a m (m ℕ.* k))) (cong (zpow a) (sym (NP.*-suc m k))))

-- p ∣ a − b  ⇒  p^(k+1) ∣ a^(p^k) − b^(p^k).
lift-iter : ∀ n k a b → pw (suc n) 1 ∣ (a - b) → pw (suc n) (suc k) ∣ (zpow a (suc n ^ k) - zpow b (suc n ^ k))
lift-iter n zero a b h = subst (pw (suc n) 1 ∣_) (sym (one a b)) h
  where
  one : ∀ a b → a * + 1 - b * + 1 ≡ a - b
  one = solve-∀
lift-iter n (suc k) a b h = subst (pw (suc n) (suc (suc k)) ∣_) (cong₂ (λ x y → x - y) (e a) (e b))
  (lift-pow n k (zpow a (suc n ^ k)) (zpow b (suc n ^ k)) (lift-iter n k a b h))
  where
  e : ∀ c → zpow (zpow c (suc n ^ k)) (suc n) ≡ zpow c (suc n ^ suc k)
  e c = trans (zpow-zpow c (suc n ^ k) (suc n)) (cong (zpow c) (NP.*-comm (suc n ^ k) (suc n)))

------------------------------------------------------------------------
-- Ghost components

-- Term i of the m-th ghost component: p^i · x_i^(p^(m−i)).
term : ℕ → ℕ → (ℕ → ℤ) → ℕ → ℤ
term p m x i = pw p i * zpow (x i) (p ^ (m ∸ i))

-- w_m(x) = Σ_{i≤m} p^i x_i^(p^(m−i)).
ghost : ℕ → ℕ → (ℕ → ℤ) → ℤ
ghost p m x = sumZ (suc m) (term p m x)

private
  dvd-sumZ : ∀ n d (f : ℕ → ℤ) → (∀ i → i <ₙ n → d ∣ f i) → d ∣ sumZ n f
  dvd-sumZ zero d f h = divides (+ 0) (sym (ZP.*-zeroˡ d))
  dvd-sumZ (suc n) d f h = ∣m∣n⇒∣m+n (dvd-sumZ n d f (λ i i<n → h i (NP.m<n⇒m<1+n i<n))) (h n (NP.n<1+n n))

  pw-mono : ∀ p {a b} → a ≤ b → pw p a ∣ pw p b
  pw-mono p {a} le with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , refl = divides (pw p o) (trans (sym (pw-+ p a o)) (ZP.*-comm (pw p a) (pw p o)))

  diff-factor : ∀ P u v → P * u + ℤ.-[1+ 0 ] * (P * v) ≡ P * (u - v)
  diff-factor = solve-∀

  -- one term of the difference
  term-diff : ∀ n m L (x y : ℕ → ℤ) → L ≤ suc m → (∀ i → i <ₙ L → pw (suc n) 1 ∣ (x i - y i)) →
    ∀ i → i <ₙ suc m → pw (suc n) L ∣ (term (suc n) m x i + ℤ.-[1+ 0 ] * term (suc n) m y i)
  term-diff n m L x y le h i i<m with NP.≤-<-connex L i
  ... | inj₁ L≤i = subst (pw (suc n) L ∣_) (sym (diff-factor (pw (suc n) i) (zpow (x i) (suc n ^ (m ∸ i))) (zpow (y i) (suc n ^ (m ∸ i)))))
                     (∣m⇒∣m*n _ (pw-mono (suc n) L≤i))
  ... | inj₂ i<L = subst (pw (suc n) L ∣_) (sym (diff-factor (pw (suc n) i) (zpow (x i) (suc n ^ (m ∸ i))) (zpow (y i) (suc n ^ (m ∸ i)))))
                     (∣-trans (pw-mono (suc n) le) (subst (λ t → t ∣ pw (suc n) i * (zpow (x i) (suc n ^ k) - zpow (y i) (suc n ^ k))) exps (*-monoʳ-∣ (pw (suc n) i) core)))
    where
    k = m ∸ i
    core : pw (suc n) (suc k) ∣ (zpow (x i) (suc n ^ k) - zpow (y i) (suc n ^ k))
    core = lift-iter n k (x i) (y i) (h i i<L)
    i≤m : i ≤ m
    i≤m = NP.≤-pred i<m
    split : i ℕ.+ suc k ≡ suc m
    split = trans (NP.+-suc i k) (cong suc (NP.m+[n∸m]≡n i≤m))
    exps : pw (suc n) i * pw (suc n) (suc k) ≡ pw (suc n) (suc m)
    exps = trans (pw-+ (suc n) i (suc k)) (cong (pw (suc n)) split)

-- p^L ∣ w_m(x) − w_m(y) whenever p ∣ x_i − y_i for i < L ≤ m+1.
ghost-lift : ∀ n m L (x y : ℕ → ℤ) → L ≤ suc m → (∀ i → i <ₙ L → pw (suc n) 1 ∣ (x i - y i)) →
  pw (suc n) L ∣ (ghost (suc n) m x - ghost (suc n) m y)
ghost-lift n m L x y le h = subst (pw (suc n) L ∣_) (sym eq) (dvd-sumZ (suc m) (pw (suc n) L) _ (term-diff n m L x y le h))
  where
  tx = term (suc n) m x
  ty = term (suc n) m y
  eq : ghost (suc n) m x - ghost (suc n) m y ≡ sumZ (suc m) (λ i → tx i + ℤ.-[1+ 0 ] * ty i)
  neg : ∀ a b → a - b ≡ a + ℤ.-[1+ 0 ] * b
  neg = solve-∀
  eq = trans (neg (sumZ (suc m) tx) (sumZ (suc m) ty))
         (trans (cong (λ t → sumZ (suc m) tx + t) (sym (sumZ-scale (suc m) ℤ.-[1+ 0 ] ty)))
                (sym (sumZ-add (suc m) tx (λ i → ℤ.-[1+ 0 ] * ty i))))
