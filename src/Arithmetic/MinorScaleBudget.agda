{-# OPTIONS --safe --without-K #-}
-- Convert a multiplicative bound on a nonzero minor into an additive
-- budget for the same minor at every listed prime. The shift H is free
-- since a square minor uses as many rows as columns.
module Arithmetic.MinorScaleBudget where

open import Data.Nat.Base using (ℕ; zero; suc; _^_; ≢-nonZero)
  renaming (_+_ to _+ₙ_; _*_ to _*ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as N
open import Data.Nat.Logarithm using (⌊log₂_⌋; ⌈log₂_⌉; 2^⌊log₂n⌋≤n; n≤2^⌈log₂n⌉)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base using (ℤ; ∣_∣; +_; 0ℤ; _+_; _-_; _≤_; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Matrix.Determinant Z.+-*-commutativeRing using () renaming (∏ to ∏ℤ)
open import Arithmetic.FinProductPower using (Σ′; ∏; ∏-pow; ∏-mono)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeBudget using (Primes)
open import Arithmetic.PrimeLogLedger using (expense; product-bound; reflect)

private
  variable k : ℕ

  pow-prod : ∀ L (f : Fin k → ℕ) → ∏ f ^ L ≡ ∏ (λ i → f i ^ L)
  pow-prod {zero} L f = N.^-zeroˡ L
  pow-prod {suc k} L f = trans (N.^-distribʳ-* L (f fz) (∏ (λ i → f (fs i))))
    (cong (f fz ^ L *ₙ_) (pow-prod L (λ i → f (fs i))))

  abs-prod : ∀ (w : Fin k → ℤ) → ∣ ∏ℤ w ∣ ≡ ∏ (λ i → ∣ w i ∣)
  abs-prod {zero} w = refl
  abs-prod {suc k} w = trans (Z.abs-* (w fz) (∏ℤ (λ i → w (fs i))))
    (cong (∣ w fz ∣ *ₙ_) (abs-prod (λ i → w (fs i))))

  pair : ∀ H (p q : Fin k → ℕ) →
    wsum (λ i → H - + p i) + wsum (λ i → + q i - H) ≡ + Σ′ q - + Σ′ p
  pair {zero} H p q = refl
  pair {suc k} H p q =
    trans (balance H (+ p fz) (+ q fz) (wsum (λ i → H - + P i)) (wsum (λ i → + Q i - H)))
    (trans (cong (λ b → (+ q fz - + p fz) + b) (pair H P Q))
    (trans (collect (+ p fz) (+ q fz) (+ Σ′ P) (+ Σ′ Q))
      (cong₂ _-_ (sym (Z.pos-+ (q fz) (Σ′ Q))) (sym (Z.pos-+ (p fz) (Σ′ P))))))
    where
    P = λ i → p (fs i)
    Q = λ i → q (fs i)
    balance : ∀ h a b x y → (h - a + x) + (b - h + y) ≡ (b - a) + (x + y)
    balance = solve-∀
    collect : ∀ a b x y → (b - a) + (y - x) ≡ b + y - (a + x)
    collect = solve-∀

  shift : ∀ H e (p q : Fin k → ℕ) → e +ₙ Σ′ p ≤ₙ Σ′ q →
    + e ≤ wsum (λ i → H - + p i) + wsum (λ i → + q i - H)
  shift H e p q le = Z.≤-trans (Z.≤-reflexive (sym (cancel (+ e) (+ Σ′ p))))
    (Z.≤-trans (Z.+-monoˡ-≤ (Data.Integer.Base.- (+ Σ′ p))
      (Z.≤-trans (Z.≤-reflexive (sym (Z.pos-+ e (Σ′ p)))) (+≤+ le)))
      (Z.≤-reflexive (sym (pair H p q))))
    where
    cancel : ∀ x y → x + y - y ≡ x
    cancel = solve-∀

-- p and q can be any certified lower and upper exponents. In particular
-- they can be constant on all copies of the same original row or column.
account : ∀ L {qs} → Primes qs → Unique qs → ∀ H d → d ≢ 0ℤ →
  (w : Fin k → ℤ) (cost p q : Fin k → ℕ) →
  ∣ d ∣ *ₙ ∣ ∏ℤ w ∣ ≤ₙ ∏ cost →
  (∀ i → 2 ^ p i ≤ₙ ∣ w i ∣ ^ L) → (∀ i → cost i ^ L ≤ₙ 2 ^ q i) →
  + expense L qs d ≤ wsum (λ i → H - + p i) + wsum (λ i → + q i - H)
account L {qs} ps us H d nz w cost p q bound lo hi =
  shift H (expense L qs d) p q (reflect
    (N.≤-trans (N.≤-reflexive (N.^-distribˡ-+-* 2 (expense L qs d) (Σ′ p)))
    (N.≤-trans (N.*-mono-≤ (product-bound L ps us d nz) rows)
    (N.≤-trans (N.≤-reflexive (sym (N.^-distribʳ-* L ∣ d ∣ ∣ ∏ℤ w ∣)))
    (N.≤-trans (N.^-monoˡ-≤ L bound) cols)))))
  where
  rows : 2 ^ Σ′ p ≤ₙ ∣ ∏ℤ w ∣ ^ L
  rows = N.≤-trans (N.≤-reflexive (sym (∏-pow 2 p)))
    (N.≤-trans (∏-mono lo) (N.≤-reflexive
      (sym (trans (cong (_^ L) (abs-prod w)) (pow-prod L (λ i → ∣ w i ∣))))))
  cols : ∏ cost ^ L ≤ₙ 2 ^ Σ′ q
  cols = N.≤-trans (N.≤-reflexive (pow-prod L cost))
    (N.≤-trans (∏-mono hi) (N.≤-reflexive (∏-pow 2 q)))

lower : ℕ → ℤ → ℕ
lower L w = ⌊log₂ ∣ w ∣ ^ L ⌋

upper : ℕ → ℕ → ℕ
upper L c = ⌈log₂ c ^ L ⌉

lower-bound : ∀ L w → w ≢ 0ℤ → 2 ^ lower L w ≤ₙ ∣ w ∣ ^ L
lower-bound L w nz = 2^⌊log₂n⌋≤n (∣ w ∣ ^ L)
  {{N.m^n≢0 ∣ w ∣ L {{≢-nonZero (λ eq → nz (Z.∣i∣≡0⇒i≡0 eq))}}}}

upper-bound : ∀ L c → c ^ L ≤ₙ 2 ^ upper L c
upper-bound L c = n≤2^⌈log₂n⌉ (c ^ L)
