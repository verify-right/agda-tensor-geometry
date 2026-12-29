{-# OPTIONS --safe --without-K #-}
-- Integer column scores are shifts of natural exponents.
--
-- For x : Fin n → ℤ there are M ∈ ℤ and e : Fin n → ℕ with x_j = M − e_j for all j. Take M = Σ_j |x_j|;
-- then x_j ≤ |x_j| ≤ M, so M − x_j is a natural number. Used to apply `Arithmetic.MinorScoreConcave` to
-- arbitrary integer scores, where the scaling B = A·diag(p^{e_j}) needs nonnegative exponents.
module Arithmetic.ColumnScoreShift where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; ∣_∣; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

asum : ∀ {n} → (Fin n → ℤ) → ℕ
asum {zero} x = 0
asum {suc n} x = ∣ x zero ∣ + asum (λ j → x (suc j))

abs≤asum : ∀ {n} (x : Fin n → ℤ) j → ∣ x j ∣ ℕ.≤ asum x
abs≤asum {suc n} x zero = NP.m≤m+n _ _
abs≤asum {suc n} x (suc j) = NP.≤-trans (abs≤asum (λ i → x (suc i)) j) (NP.m≤n+m _ _)

le : ∀ i → i ℤ.≤ + ∣ i ∣
le (+ n) = ZP.≤-refl
le ℤ.-[1+ n ] = ℤ.-≤+

shift : ∀ {n} (x : Fin n → ℤ) → ∃ λ (M : ℤ) → ∃ λ (e : Fin n → ℕ) → ∀ j → x j ≡ M - + e j
shift {n} x = M , e , eq
  where
  M : ℤ
  M = + asum x
  nonneg : ∀ j → + 0 ℤ.≤ M - x j
  nonneg j = ZP.i≤j⇒0≤j-i (ZP.≤-trans (le (x j)) (ℤ.+≤+ (abs≤asum x j)))
  e : Fin n → ℕ
  e j = ∣ M - x j ∣
  eq : ∀ j → x j ≡ M - + e j
  eq j = trans (sym (cancel M (x j))) (cong (λ z → M - z) (sym (ZP.0≤i⇒+∣i∣≡i (nonneg j))))
    where
    cancel : ∀ M a → M - (M - a) ≡ a
    cancel = solve-∀
