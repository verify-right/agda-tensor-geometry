{-# OPTIONS --safe --without-K #-}
-- Fixed alphabet step in the proof of Theorem 2.2, https://arxiv.org/abs/2411.15789v2.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.RationalBlocking (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.AdmissibleDoubleBlocking A using (letter-bound; word-rate-bound)
open import Tensor.AdmissibleDoubleBlockingProduct A using (Σ-mono; sum-counts; prodFin≡∏)
open import Tensor.AdmissibleDoubleBlockingDecomp A using (quot; rem; rem≤; quot-rem)
open import Tensor.AdmissibleRightBilinear A using (RightBilinear; pow)
open import Tensor.AdmissibleWordExpansionBound A using (pow-bound-by)
open import Tensor.BlockSort using (counts)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.RationalProductPower using (blocks)
open import Data.Nat.Base using (ℕ; suc; _*_; _^_; _≤_; NonZero)
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; m*n/n≡m; /-monoˡ-≤; m/n*n≤m)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; map; length)
open import Data.Vec.Base using (toList)
open import Data.Vec.Properties using (length-toList)
open import Relation.Binary.PropositionalEquality using (sym)

module _ (Rg : Regrouping∼) {m} (S : Fin m → Pow 1)
         (L X : Fin m → ℕ) (nz : ∀ i → NonZero (L i))
         (a b : ℕ) (ba : b ≤ a) (hx : ∀ i → Pw Rg (S i) (L i) ≤ X i)
         (rate : ∀ i → b ^ L i * X i ≤ a ^ L i) where

  word : ∀ n (w : List (Fin m)) → length w ≤ n →
    b ^ n * F (prod Rg (map S w)) ≤ ∏ (λ i → suc bound ^ L i) * a ^ n
  word n w hn = ≤-trans (*-monoʳ-≤ (b ^ n)
    (≤-trans (word-rate-bound Rg S L X q r w hx (rem≤ L nz c) (quot-rem L nz c))
      (≤-reflexive (prodFin≡∏ (letter-bound Rg S L X q r)))))
    (blocks X L q (λ i → suc bound ^ L i) a b n ba rate
      (≤-trans (Σ-mono {f = λ i → L i * q i} {g = c} fits)
        (≤-trans (≤-reflexive (sum-counts w)) hn)))
    where
    c = counts w
    q = quot L nz c
    r = rem L nz c
    fits : ∀ i → L i * q i ≤ c i
    fits i = ≤-trans (≤-reflexive (*-comm (L i) (q i)))
      (≤-trans (m≤m+n (q i * L i) (r i)) (≤-reflexive (sym (quot-rem L nz c i))))

-- A common integer upper bound on all word values lets us reuse pow-bound-by.
power : ∀ (R : RightBilinear) (Rg : Regrouping∼) {k} (S : Fin (suc k) → Pow 1)
  (L X : Fin (suc k) → ℕ) (nz : ∀ i → NonZero (L i)) a b {{_ : NonZero b}} →
  b ≤ a → (∀ i → Pw Rg (S i) (L i) ≤ X i) → (∀ i → b ^ L i * X i ≤ a ^ L i) →
  ∀ n → b ^ n * F (pow R S n) ≤ suc k ^ n * (∏ (λ i → suc bound ^ L i) * a ^ n)
power R Rg {k} S L X nz a b ba hx rate n =
  ≤-trans (≤-reflexive (*-comm D (F (pow R S n))))
    (≤-trans (*-monoˡ-≤ D (pow-bound-by R Rg S n (U / D) λ w →
      floor-bound (F (prod Rg (map S (toList w))))
        (word Rg S L X nz a b ba hx rate n (toList w) (≤-reflexive (length-toList w)))))
      (≤-trans (≤-reflexive (*-assoc (suc k ^ n) (U / D) D))
        (*-monoʳ-≤ (suc k ^ n) (m/n*n≤m U D))))
  where
  D = b ^ n
  U = ∏ (λ i → suc bound ^ L i) * a ^ n
  instance
    positive : NonZero D
    positive = m^n≢0 b n
  floor-bound : ∀ x → D * x ≤ U → x ≤ U / D
  floor-bound x h = ≤-trans (≤-reflexive (sym (m*n/n≡m x D)))
    (/-monoˡ-≤ D (≤-trans (≤-reflexive (*-comm x D)) h))

open import Tensor.RateTransferConst A using (const-poly)
open import Arithmetic.OverheadElim using (overhead-elim-bounded)
open import Data.Nat.Base using (s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

-- For each fixed outer length n the constant c n can be arbitrarily large.
-- Eliminate it in m before eliminating the polynomial p in n.
double-limit : ∀ D N (p c M : ℕ → ℕ) a b r s →
  (∀ n → N ≤ n → p n ≤ suc n ^ D) →
  (∀ n → N ≤ n → ∀ m → M n ≤ m →
    ((b * r) ^ n) ^ m ≤ p n ^ m * (c n * ((a * s) ^ n) ^ m)) →
  b * r ≤ a * s
double-limit D N p c M a b r s poly h =
  overhead-elim-bounded D N p (b * r) (a * s) poly λ n hn →
    overhead-elim-bounded (c n) (suc (M n)) (λ _ → c n)
      ((b * r) ^ n) (p n * (a * s) ^ n)
      (λ m hm → const-poly (c n) m (≤-trans (s≤s z≤n) hm))
      (λ m hm → ≤-trans (h n hn m (≤-trans (n≤1+n (M n)) hm))
        (≤-reflexive (shuffle (p n) (c n) ((a * s) ^ n) m)))
  where
  shuffle : ∀ x y z m → x ^ m * (y * z ^ m) ≡ y * (x * z) ^ m
  shuffle x y z m = trans (sym (*-assoc (x ^ m) y (z ^ m)))
    (trans (cong (_* z ^ m) (*-comm (x ^ m) y))
    (trans (*-assoc y (x ^ m) (z ^ m)) (cong (y *_) (sym (^-distribʳ-* m x z)))))
