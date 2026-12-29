{-# OPTIONS --safe --without-K #-}
-- Hinge comparison for the maximal minor-score profile at a prime.
--
-- Let D_k (k ≤ N) be the maximal k-minor scores of an integer matrix A with column scores x, at a prime p.
-- Then
--   * N ≤ m and N ≤ n (`Arithmetic.MinorSizeBound`), so the concavity of `Arithmetic.PrimeMinorScoreConcave` applies;
--   * the profile l_i = D_{i+1} − D_i is nonincreasing, and extended by its last value beyond N (`lam`) it satisfies the
--     hypothesis of `Arithmetic.HingeComparison.hinge-compare`;
--   * Σ_{i<k} l_i = D_k − D_0 for k ≤ N (`telescope`).
-- Hence every sequence D′_k ≤ D_k − D_0 has D′_k − k h ≤ Σ_{i<r}(l_i − h)₊ for k ≤ r ≤ N (`compare`).
-- Hypothesis: p prime; D_k is the attained maximum for every k ≤ N.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PrimeProfileHinge (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Finite.SumZ using (sumZ)
open import Arithmetic.HingeComparison using (hinge; hinge-compare)
import Arithmetic.MinorSizeBound ZP.+-*-commutativeRing as MSB
import Arithmetic.PrimeMinorScoreConcave q pp as P
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)

import Arithmetic.MinorScoreConcave as MS

module Hinge {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (M : ℤ) (e : Fin n → ℕ) (ex : ∀ j → x j ≡ M - + e j)
  (N′ : ℕ) (D : ℕ → ℤ)
  (open MS P.pw P.v P.pw-div P.vdiv P.vmax P.pw-nz P.pw-zero P.pw-add P.v-pw P.v-mul A x M e ex using (IsMax))
  (mx : ∀ k → k ℕ.≤ suc N′ → IsMax k (D k)) where

  N : ℕ
  N = suc N′

  N≤mn : N ℕ.≤ m × N ℕ.≤ n
  N≤mn with proj₁ (mx N NP.≤-refl)
  ... | I , J , ne , _ = MSB.cols-bound A I J ne

  open P.Profile A x M e ex N (proj₁ N≤mn) (proj₂ N≤mn) D using (profile-nonincreasing)

  -- The profile D_{i+1} − D_i, extended by its last value.
  lam : ℕ → ℤ
  lam i = D (suc (i ⊓ N′)) - D (i ⊓ N′)

  dec : ∀ {i j} → i ℕ.≤ j → lam j ≤ lam i
  dec {i} {j} i≤j = profile-nonincreasing mx (NP.⊓-mono-≤ i≤j NP.≤-refl) (ℕ.s≤s (NP.m⊓n≤n j N′))

  telescope : ∀ k → k ℕ.≤ N → sumZ k lam ≡ D k - D 0
  telescope zero _ = sym (ZP.+-inverseʳ (D 0))
  telescope (suc k) k<N = trans (cong (λ t → t ℤ.+ lam k) (telescope k (NP.≤-trans (NP.n≤1+n k) k<N)))
    (trans (cong (λ c → (D k - D 0) ℤ.+ (D (suc c) - D c)) (NP.m≤n⇒m⊓n≡m (NP.≤-pred k<N)))
      (alg (D k) (D 0) (D (suc k))))
    where
    alg : ∀ a b c → (a - b) ℤ.+ (c - a) ≡ c - b
    alg = solve-∀

  -- Hinge comparison for the greedy profile.
  compare : ∀ h r (D′ : ℕ → ℤ) → r ℕ.≤ N → (∀ k → k ℕ.≤ r → D′ k ≤ D k - D 0) →
    ∀ k → k ℕ.≤ r → D′ k - sumZ k (λ _ → h) ≤ hinge lam h dec r
  compare h r D′ r≤N dom = hinge-compare lam h dec r D′
    (λ k k≤r → subst (D′ k ≤_) (sym (telescope k (NP.≤-trans k≤r r≤N))) (dom k k≤r))
