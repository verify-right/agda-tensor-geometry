{-# OPTIONS --safe --without-K #-}
-- Hinge form of a decreasing profile.
--
-- Let λ_0 ≥ λ_1 ≥ … be integers, D_k = Σ_{i<k} λ_i, h an integer, and (z)₊ = max(z, 0). For r ≥ 0
--     Z(h) = max_{0≤k≤r} (D_k − k h) = Σ_{i<r} (λ_i − h)₊.                      (`hinge-max`)
-- Consequence (`hinge-compare`): if D′_k ≤ D_k for k ≤ r, then D′_k − k h ≤ Σ_{i<r} (λ_i − h)₊ for
-- every k ≤ r. Hence a profile dominated by D in prefix sums has hinge value at most that of λ.
-- Proof. Each partial sum Σ_{i<k}(λ_i − h) is at most Σ_{i<r}(λ_i − h)₊ since z ≤ z₊ and z₊ ≥ 0
-- (`partial≤hinge`). Conversely, induct on r: if λ_r > h then every earlier λ_i exceeds h, because λ
-- is decreasing, so the hinge sum equals the full partial sum and k = r+1 attains it; otherwise
-- (λ_r − h)₊ = 0 and the induction hypothesis applies (`attained`).
-- Use: the sharp-comparison profile D_k of `Arithmetic.PrefixMatrixBound` satisfies the lower and
-- upper prefix bounds of `Arithmetic.PrefixProfileBound`; this module converts a prefix-sum
-- inequality into an inequality of hinge values, which are the nonnegative piecewise-linear tests
-- of the exponential rank functional.
module Arithmetic.HingeComparison where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _⊔_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-sub)
open import Finite.SumZOrder using (sumZ-mono)

pos : ℤ → ℤ
pos z = z ⊔ + 0

z≤pos : ∀ z → z ≤ pos z
z≤pos z = ZP.i≤i⊔j z (+ 0)

0≤pos : ∀ z → + 0 ≤ pos z
0≤pos z = ZP.i≤j⊔i z (+ 0)

pos-id : ∀ {z} → + 0 ≤ z → pos z ≡ z
pos-id 0≤z = ZP.i≥j⇒i⊔j≡i 0≤z

pos-zero : ∀ {z} → z ≤ + 0 → pos z ≡ + 0
pos-zero z≤0 = ZP.i≤j⇒i⊔j≡j z≤0

module _ (lam : ℕ → ℤ) (h : ℤ) (dec : ∀ {i j} → i ℕ.≤ j → lam j ≤ lam i) where

  -- Σ_{i<k} (λ_i − h) and Σ_{i<k} (λ_i − h)₊.
  partial : ℕ → ℤ
  partial k = sumZ k (λ i → lam i - h)

  hinge : ℕ → ℤ
  hinge r = sumZ r (λ i → pos (lam i - h))

  partial≤hinge : ∀ r k → k ℕ.≤ r → partial k ≤ hinge r
  partial≤hinge zero zero _ = ZP.≤-refl
  partial≤hinge zero (suc k) ()
  partial≤hinge (suc r) k k≤ with NP.m≤n⇒m<n∨m≡n k≤
  ... | inj₁ k<r = ZP.≤-trans (partial≤hinge r k (NP.≤-pred k<r))
        (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityʳ (hinge r)))) (ZP.+-monoʳ-≤ (hinge r) (0≤pos (lam r - h))))
  ... | inj₂ refl = ZP.+-mono-≤ (partial≤hinge r r NP.≤-refl) (z≤pos (lam r - h))

  -- If every λ_i with i < r exceeds h, the hinge sum is the partial sum.
  all-pos : ∀ r → (∀ i → i ℕ.< r → + 0 ≤ lam i - h) → hinge r ≡ partial r
  all-pos r a = sumZ-cong r (λ i i<r → pos-id (a i i<r))

  attained : ∀ r → ∃ λ k → k ℕ.≤ r × hinge r ≤ partial k
  attained zero = zero , ℕ.z≤n , ZP.≤-refl
  attained (suc r) = step (ZP.≤-total (lam r - h) (+ 0))
    where
      step : (lam r - h ≤ + 0) ⊎ (+ 0 ≤ lam r - h) → ∃ λ k → k ℕ.≤ suc r × hinge (suc r) ≤ partial k
      step (inj₁ le) with attained r
      ... | k , k≤r , hk = k , NP.≤-trans k≤r (NP.n≤1+n r) ,
              ZP.≤-trans (ZP.≤-reflexive (trans (cong (λ t → hinge r + t) (pos-zero le)) (ZP.+-identityʳ (hinge r)))) hk
      step (inj₂ ge) = suc r , NP.≤-refl , ZP.≤-reflexive (all-pos (suc r) every)
        where
          every : ∀ i → i ℕ.< suc r → + 0 ≤ lam i - h
          every i i<1+r = ZP.≤-trans ge (ZP.+-monoˡ-≤ (ℤ.- h) (dec (NP.≤-pred i<1+r)))

  hinge-max : ∀ r → (∀ k → k ℕ.≤ r → partial k ≤ hinge r) × (∃ λ k → k ℕ.≤ r × partial k ≡ hinge r)
  hinge-max r = partial≤hinge r , (let k , k≤r , hk = attained r in k , k≤r , ZP.≤-antisym (partial≤hinge r k k≤r) hk)

  -- A profile dominated by D in prefix sums has hinge value at most Σ (λ_i − h)₊.
  hinge-compare : ∀ r (D′ : ℕ → ℤ) → (∀ k → k ℕ.≤ r → D′ k ≤ sumZ k lam) →
    ∀ k → k ℕ.≤ r → D′ k - sumZ k (λ _ → h) ≤ hinge r
  hinge-compare r D′ dom k k≤r = ZP.≤-trans (ZP.+-monoˡ-≤ (ℤ.- sumZ k (λ _ → h)) (dom k k≤r))
    (ZP.≤-trans (ZP.≤-reflexive (sym (sumZ-sub k lam (λ _ → h)))) (partial≤hinge r k k≤r))
