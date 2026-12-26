{-# OPTIONS --safe --without-K #-}
-- The rank weight Λ_λ(n) = Σ_p v_p(n)·λ(p) built from prime weights λ : ℕ → T in an ordered
-- domain T.  It is the rank weight `Λ` of Arithmetic.PrimeVecWeightEv.
--
-- The sum is taken over p < M and has natural-number multiples v_p(n)·λ(p) (`nsmul`).
--   LamB M n = Σ_{p<M} v_p(n)·λ(p)
--   Lam n    = LamB (n+1) n
-- Results, for n ≥ 1 written n = a+1:
--   LamB-mul    LamB M (ab) = LamB M a + LamB M b                (v_p is additive: pv-mul)
--   LamB-indep  LamB M′ n = LamB M n  for n < M ≤ M′               (v_p(n) = 0 for p > n)
--   Lam-mul     Λ(ab) = Λ(a) + Λ(b),   Λ(1) = 0
--   Lam-≥1      0 ≤ λ, 1 ≤ λ(p) for primes p  ⇒  1 ≤ Λ(r) for r ≥ 2   (r has a prime divisor)
--   Lam-mono-step  Λ(m) ≤ Λ(m+1) for m ≥ 1  ⇒  Λ-mono : 1 ≤ m ≤ n ⇒ Λ m ≤ Λ n
--
-- Monotonicity.  Λ-mono is the compatibility with the cone order of Arithmetic.PrimeVec.  It
-- is not implied by λ ≥ 0 and fails for constant λ = c > 0: Λ(4) = 2c > c = Λ(5).  It holds
-- for λ(p) = log p, where Λ(n) = log n.  Here it is reduced to successive integers
-- (`Lam-mono-step`); the step inequality stays a hypothesis.
module Arithmetic.PrimeWeightRank where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.PrimeExponent using (pv; pv-mul; pv-1)
open import Arithmetic.PrimeExponentBounds using (pv-big; pv-pos; prime-divisor)
import Data.Nat.Base as N
open N using (ℕ; zero; suc; _*_)
open import Data.Nat.Divisibility using (∣⇒≤)
import Data.Nat.Properties as NP
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module _ (T : OrderedDomain) where
  open OrderedDomain T using (Carrier; _+_; 0#; 1#; _≤_)
  open Lemmas T
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)


  ----------------------------------------------------------------
  -- natural multiples and bounded sums in T
  nsmul : ℕ → Carrier → Carrier
  nsmul zero x = 0#
  nsmul (suc k) x = x + nsmul k x

  nsmul-+ : ∀ k l x → nsmul (k N.+ l) x ≡ nsmul k x + nsmul l x
  nsmul-+ zero l x = sym (+-identityˡ _)
  nsmul-+ (suc k) l x = trans (cong (x +_) (nsmul-+ k l x)) (sym (+-assoc x _ _))

  nsmul-nonneg : ∀ k {x} → 0# ≤ x → 0# ≤ nsmul k x
  nsmul-nonneg zero 0≤x = ≤-refl
  nsmul-nonneg (suc k) 0≤x = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (OrderedDomain.+-mono-≤ T 0≤x (nsmul-nonneg k 0≤x))

  nsmul-≥ : ∀ k {x} → 0# ≤ x → 1 N.≤ k → x ≤ nsmul k x
  nsmul-≥ zero 0≤x ()
  nsmul-≥ (suc k) {x} 0≤x _ = ≤-trans (≤-reflexive (sym (+-identityʳ x))) (OrderedDomain.+-mono-≤ T (≤-refl {x}) (nsmul-nonneg k 0≤x))

  spread : ℕ → (ℕ → Carrier) → Carrier
  spread zero f = 0#
  spread (suc M) f = spread M f + f M

  spread-cong : ∀ M {f g} → (∀ n → f n ≡ g n) → spread M f ≡ spread M g
  spread-cong zero h = refl
  spread-cong (suc M) h = cong₂ _+_ (spread-cong M h) (h M)

  spread-+ : ∀ M f g → spread M (λ n → f n + g n) ≡ spread M f + spread M g
  spread-+ zero f g = sym (+-identityˡ 0#)
  spread-+ (suc M) f g = trans (cong (_+ (f M + g M)) (spread-+ M f g))
    (solve 4 (λ a b c d → ((a :+ b) :+ (c :+ d)) := ((a :+ c) :+ (b :+ d))) refl (spread M f) (spread M g) (f M) (g M))

  -- terms beyond M vanish
  spread-tail : ∀ M k f → (∀ n → M N.≤ n → f n ≡ 0#) → spread (M N.+ k) f ≡ spread M f
  spread-tail M zero f h = cong (λ t → spread t f) (NP.+-identityʳ M)
  spread-tail M (suc k) f h = trans (cong (λ t → spread t f) (NP.+-suc M k))
    (trans (cong (_+ f (M N.+ k)) (spread-tail M k f h))
      (trans (cong (spread M f +_) (h (M N.+ k) (NP.m≤m+n M k))) (+-identityʳ _)))

  spread-nonneg : ∀ M f → (∀ n → 0# ≤ f n) → 0# ≤ spread M f
  spread-nonneg zero f h = ≤-refl
  spread-nonneg (suc M) f h = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (OrderedDomain.+-mono-≤ T (spread-nonneg M f h) (h M))

  -- one nonnegative term is at most the sum
  spread-≥ : ∀ M f → (∀ n → 0# ≤ f n) → ∀ i → i N.< M → f i ≤ spread M f
  spread-≥ zero f h i ()
  spread-≥ (suc M) f h i i<sM with NP.m<1+n⇒m<n∨m≡n i<sM
  ... | inj₁ i<M = ≤-trans (spread-≥ M f h i i<M)
        (≤-trans (≤-reflexive (sym (+-identityʳ _))) (OrderedDomain.+-mono-≤ T (≤-refl {spread M f}) (h M)))
  ... | inj₂ refl = ≤-trans (≤-reflexive (sym (+-identityˡ _))) (OrderedDomain.+-mono-≤ T (spread-nonneg M f h) (≤-refl {f M}))

  ----------------------------------------------------------------
  -- the weight
  module _ (lam : ℕ → Carrier) where
    term : ℕ → ℕ → Carrier
    term n p = nsmul (pv p n) (lam p)

    LamB : ℕ → ℕ → Carrier
    LamB M n = spread M (term n)

    Lam : ℕ → Carrier
    Lam n = LamB (suc n) n

    LamB-mul : ∀ M a b → LamB M (suc a * suc b) ≡ LamB M (suc a) + LamB M (suc b)
    LamB-mul M a b = trans (spread-cong M {term (suc a * suc b)} {λ p → term (suc a) p + term (suc b) p} (λ p → trans (cong (λ k → nsmul k (lam p)) (pv-mul p a b)) (nsmul-+ (pv p (suc a)) (pv p (suc b)) (lam p))))
      (spread-+ M (term (suc a)) (term (suc b)))

    LamB-1 : ∀ M → LamB M 1 ≡ 0#
    LamB-1 zero = refl
    LamB-1 (suc M) = trans (cong₂ _+_ (LamB-1 M) (cong (λ k → nsmul k (lam M)) (pv-1 M))) (+-identityˡ 0#)

    LamB-indep : ∀ a M M′ → suc a N.< M → M N.≤ M′ → LamB M′ (suc a) ≡ LamB M (suc a)
    LamB-indep a M M′ a<M M≤M′ with NP.m≤n⇒∃[o]m+o≡n M≤M′
    ... | k , refl = spread-tail M k (term (suc a)) (λ p M≤p →
        cong (λ e → nsmul e (lam p)) (pv-big p a (NP.<-≤-trans a<M M≤p)))

    Lam-mul : ∀ a b → Lam (suc a * suc b) ≡ Lam (suc a) + Lam (suc b)
    Lam-mul a b = trans (LamB-mul B a b)
      (cong₂ _+_ (LamB-indep a (suc (suc a)) B (NP.n<1+n (suc a)) a≤B) (LamB-indep b (suc (suc b)) B (NP.n<1+n (suc b)) b≤B))
      where
      B = suc (suc a * suc b)
      a≤B : suc (suc a) N.≤ B
      a≤B = N.s≤s (NP.m≤m*n (suc a) (suc b))
      b≤B : suc (suc b) N.≤ B
      b≤B = N.s≤s (NP.m≤n*m (suc b) (suc a))

    Lam-1 : Lam 1 ≡ 0#
    Lam-1 = LamB-1 2

    -- Λ(r) ≥ 1 for r ≥ 2
    module _ (λ≥0 : ∀ p → 0# ≤ lam p) (λ≥1 : ∀ p → Prime p → 1# ≤ lam p) where
      term-nonneg : ∀ n p → 0# ≤ term n p
      term-nonneg n p = nsmul-nonneg (pv p n) (λ≥0 p)

      Lam-≥1 : ∀ a → 1# ≤ Lam (suc (suc a))
      Lam-≥1 a with prime-divisor a
      ... | p , pp , d = ≤-trans (λ≥1 p pp) (≤-trans (nsmul-≥ (pv p (suc (suc a))) (λ≥0 p) (pv-pos p (suc a) pp d))
        (spread-≥ (suc (suc (suc a))) (term (suc (suc a))) (term-nonneg _) p (N.s≤s (∣⇒≤ d))))

    -- monotonicity from successive integers
    module _ (step : ∀ m → Lam (suc m) ≤ Lam (suc (suc m))) where
      mono-+ : ∀ m o → Lam (suc m) ≤ Lam (suc m N.+ o)
      mono-+ m zero = ≤-reflexive (cong Lam (sym (NP.+-identityʳ (suc m))))
      mono-+ m (suc o) = ≤-trans (mono-+ m o) (≤-trans (step (m N.+ o)) (≤-reflexive (cong Lam (sym (NP.+-suc (suc m) o)))))

      Lam-mono : ∀ {m n} → 1 N.≤ m → m N.≤ n → Lam m ≤ Lam n
      Lam-mono {suc m} {n} _ m≤n with NP.m≤n⇒∃[o]m+o≡n m≤n
      ... | o , refl = mono-+ m o
