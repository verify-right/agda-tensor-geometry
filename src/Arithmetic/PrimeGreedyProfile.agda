{-# OPTIONS --safe --without-K #-}
-- End-to-end hinge comparison for the maximal minor scores of an integer matrix at a prime.
--
-- Hypotheses: p prime; A an integer m × n matrix with a nonzero r-minor, r = N′ + 1; x any integer column scores.
-- Construction. The greedy columns c_0, …, c_{r−1} come from `GreedyExistence`; d_k is the gcd of all k-minors on
-- the columns c_0 … c_{k−1} (`Arithmetic.TorsionDeterminantalDivisor.family-gcd`). It is nonzero because the
-- greedy stage has a nonzero minor on these columns. With these data `PrefixMatrixBound.Greedy.D-max` holds
-- for k ≤ r, so `PrimeProfileHinge.Hinge` applies: N ≤ m, n, the profile D_{k+1} − D_k is nonincreasing, and for every
-- D′ with D′_k ≤ D_k − D_0 (k ≤ s ≤ r) one has D′_k − k·h ≤ Σ_{i<s}(λ_i − h)₊, where λ is the clipped profile
-- (`compare`).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PrimeGreedyProfile (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; toℕ; funToFin; finToFun) renaming (zero to fz)
open import Data.Fin.Properties using (finToFun-funToFin)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣⇒∣ᵤ; ∣ᵤ⇒∣; 0∣⇒≡0)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; family-gcd-divides; family-gcd-greatest; choice)
open import Arithmetic.GreedySequence using (State; module Chain)
open import Arithmetic.GreedyExistence using (exist)
open import Arithmetic.ColumnScoreShift using (shift)
import Arithmetic.PrimeMinorScoreConcave q pp as P
import Arithmetic.PrefixMatrixBound as PMB
import Arithmetic.PrimeProfileHinge q pp as PH

-- The gcd of all k-minors on fixed columns J.
module Gcd {m n : ℕ} (A : Matrix m n) {k : ℕ} (J : Fin k → Fin n) where

  fam : Fin (m ℕ.^ k) → ℕ
  fam i = ∣ det (λ a b → A (choice m k i a) (J b)) ∣

  dJ : ℤ
  dJ = + family-gcd fam

  dJ-div : ∀ (I : Fin k → Fin m) → dJ ∣ det (λ a b → A (I a) (J b))
  dJ-div I = ∣ᵤ⇒∣ (subst (family-gcd fam ND.∣_) (cong ∣_∣ same) (family-gcd-divides fam (funToFin I)))
    where
    same : det (λ a b → A (choice m k (funToFin I) a) (J b)) ≡ det (λ a b → A (I a) (J b))
    same = det-cong (λ a b → cong (λ t → A t (J b)) (finToFun-funToFin I a))

  dJ-great : ∀ h → (∀ (I : Fin k → Fin m) → h ∣ det (λ a b → A (I a) (J b))) → h ∣ dJ
  dJ-great h hd = ∣ᵤ⇒∣ (family-gcd-greatest fam (λ i → ∣⇒∣ᵤ (hd (choice m k i))))

  dJ-nz : ∀ (I : Fin k → Fin m) → det (λ a b → A (I a) (J b)) ≢ + 0 → dJ ≢ + 0
  dJ-nz I ne z = ne (0∣⇒≡0 (subst (_∣ det (λ a b → A (I a) (J b))) z (dJ-div I)))

module Result {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (N′ : ℕ)
  (I₀ : Fin (suc N′) → Fin m) (J₀ : Fin (suc N′) → Fin n)
  (nz₀ : det (λ a b → A (I₀ a) (J₀ b)) ≢ + 0) where

  N : ℕ
  N = suc N′

  module C = Chain A x N (J₀ fz) (exist A x N (J₀ fz) I₀ J₀ nz₀)

  c : ℕ → Fin n
  c = C.c

  Jk : ∀ k → Fin k → Fin n
  Jk k b = c (toℕ b)

  d : ℕ → ℤ
  d k = Gcd.dJ A (Jk k)

  d≠0 : ∀ k → k ℕ.≤ N → d k ≢ + 0
  d≠0 k k≤N = Gcd.dJ-nz A (Jk k) (State.rows s) nz
    where
    s = C.S k k≤N
    nz : det (λ a b → A (State.rows s a) (Jk k b)) ≢ + 0
    nz z = State.nonzero s (trans (det-cong (λ a b → cong (A (State.rows s a)) (C.coherence k k≤N b))) z)

  d-div : ∀ k → k ℕ.≤ N → ∀ (I : Fin k → Fin m) → d k ∣ det (λ a b → A (I a) (Jk k b))
  d-div k _ = Gcd.dJ-div A (Jk k)

  d-great : ∀ k → k ℕ.≤ N → ∀ h → (∀ (I : Fin k → Fin m) → h ∣ det (λ a b → A (I a) (Jk k b))) → h ∣ d k
  d-great k _ = Gcd.dJ-great A (Jk k)

  d0 : P.v (d 0) ≡ 0
  d0 = cong P.v {x = d 0} {y = + 1} refl `trans` P.v1
    where _`trans`_ = trans

  open PMB.Greedy P.pw P.v P.pw-div P.vdiv P.vmax P.v1 A x N c d d≠0 d-div d-great
    (λ k lt → C.sequence-threshold k lt) d0 using (D; D-max; profile-≤-g; matrix-prefix-bound) public

  M : ℤ
  M = proj₁ (shift x)

  e : Fin n → ℕ
  e = proj₁ (proj₂ (shift x))

  ex : ∀ j → x j ≡ M ℤ.- + e j
  ex = proj₂ (proj₂ (shift x))

  open PH.Hinge A x M e ex N′ D (λ k k≤N → D-max k k≤N) public using (lam; dec; telescope; compare)
