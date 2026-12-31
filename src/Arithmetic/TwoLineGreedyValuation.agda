{-# OPTIONS --safe --without-K #-}
-- Greedy grades and the valuation step for the two-line lift W = V ⊗ P.
--
-- Setting. V is an integer m × m′ matrix with a nonzero minor on rows i and columns j, of size suc k. P has an integer
-- inverse Q (`Arithmetic.TwoLineKronMinor`). x : Fin m′ → ℤ are the column scores of V. The lift W = V ⊗ P has the
-- expanded columns combine j l, each with the score of its original column j (`liftScore`). Its selected minor has
-- size N = 2(k+1) and is nonzero by `TwoLineKronMinor.lift-minor-≢0`.
--
-- Scores and valuation (p-adic, as in `Arithmetic.PrimeMinorScoreConcave`). The score of a minor (I, J) is
-- Σ_{j∈J} x_j − v(det); D_k is the maximal score over nonzero k-minors; the local profile is ℓ_k = D_{k+1} − D_k.
-- The greedy columns c_k have grades g_k = x(c_k) (`Arithmetic.GreedyExistence`).
--
-- Results for the lift W (no hypothesis beyond the rank data of the lift):
--   (c) `grade`: every k+1 columns with a nonzero (k+1)-minor include one of score ≤ g_k, for k < N.
--   (d1) `local-≤`: ℓ_k ≤ g_k for k < N (`PrefixMatrixBound.Greedy.profile-≤-g`).
--   (d2) `greedy-valuation`: for every row selection I with det W_{I,c} ≠ 0,
--          Σ_{k<N} (g_k − ℓ_k) ≤ v(det W_{I,c}).
--        Proof: the sum is at most v(d_N) (`PrefixMatrixBound.Greedy.matrix-prefix-bound`), where d_N is the gcd of the
--        N-minors on c; d_N divides det W_{I,c}, so v(d_N) ≤ v(det W_{I,c}).
--   (d3) `greedy-minor`: such a row selection I exists, from the nonzero greedy stage N.
-- Row operations (`Arithmetic.MinorRowOperation`) are not used: W is the matrix itself, not a row-reduced form.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.TwoLineGreedyValuation (q : ℕ) (pp : Prime (suc (suc q))) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Fin.Base as Fin
open Fin using (toℕ)
open Fin using (Fin; remQuot)
open import Data.Product.Base using (proj₁; proj₂; _,_; ∃)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_; _≤_)
import Data.Integer.Properties as ZP
import Data.Nat.Properties as NP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-trans)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; I; _·_; _≋_)
open import Matrix.KroneckerMinor ZP.+-*-commutativeRing using (_⊠_)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (_⊗_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Finite.SumZ using (sumZ)
open import Arithmetic.TwoLineKronMinor
import Arithmetic.PrimeGreedyProfile q pp as PG
import Arithmetic.PrimeMinorScoreConcave q pp as P
import Arithmetic.GreedyExistence as GE
import Arithmetic.GreedySequence as GS

-- Scores of the expanded columns: combine j l has the score of j.
liftScore : ∀ {n} → (Fin n → ℤ) → Fin (n ℕ.* 2) → ℤ
liftScore {n} x c = x (proj₁ (remQuot {n} 2 c))

module Lift {m m′ k : ℕ} (V : Matrix m m′) (P₂ Q₂ : Matrix 2 2) (PQ : (P₂ · Q₂) ≋ I)
  (x : Fin m′ → ℤ) (i : Fin (suc k) → Fin m) (j : Fin (suc k) → Fin m′)
  (vz : det (λ a b → V (i a) (j b)) ≢ + 0) where

  W : Matrix (m ℕ.* 2) (m′ ℕ.* 2)
  W = V ⊗ P₂

  xW : Fin (m′ ℕ.* 2) → ℤ
  xW = liftScore x

  N′ : ℕ
  N′ = suc (k ℕ.* 2)

  I₀ : Fin (suc N′) → Fin (m ℕ.* 2)
  I₀ = i ⊠ idF

  J₀ : Fin (suc N′) → Fin (m′ ℕ.* 2)
  J₀ = j ⊠ idF

  nz₀ : det (λ a b → W (I₀ a) (J₀ b)) ≢ + 0
  nz₀ = lift-minor-≢0 V P₂ i j vz (inverse-⇒-det≢0 P₂ Q₂ PQ)

  open PG.Result W xW N′ I₀ J₀ nz₀ using (N; c; d; D; D-max; profile-≤-g; matrix-prefix-bound; Jk; d-div)

  -- (c) every k+1 columns with a nonzero (k+1)-minor include one of score at most the grade g_k.
  grade : ∀ k′ → suc k′ ℕ.≤ N → ∀ (I : Fin (suc k′) → Fin (m ℕ.* 2)) (J : Fin (suc k′) → Fin (m′ ℕ.* 2)) →
    det (λ a b → W (I a) (J b)) ≢ + 0 → ∃ λ q′ → xW (J q′) ≤ xW (c k′)
  grade k′ lt = GE.greedy-threshold W xW (suc N′) (J₀ Fin.zero) I₀ J₀ nz₀ k′ lt

  -- (d1) The local profile ℓ_k = D_{k+1} − D_k is at most the grade g_k = x(c_k) for k < N.
  local-≤ : ∀ k′ → k′ ℕ.< N → D (suc k′) - D k′ ≤ xW (c k′)
  local-≤ = profile-≤-g

  -- (d3) The greedy stage N has a nonzero minor on the greedy columns c_0 … c_{N−1}.
  -- The stage is kept opaque: unfolding the greedy recursion at a symbolic N is too expensive.
  abstract
    stageN : GS.State W xW N
    stageN = GS.Chain.S W xW N (J₀ Fin.zero) (GE.exist W xW N (J₀ Fin.zero) I₀ J₀ nz₀) N NP.≤-refl

    stageN-cols : ∀ b → GS.State.cols stageN b ≡ c (toℕ b)
    stageN-cols b = GS.Chain.coherence W xW N (J₀ Fin.zero) (GE.exist W xW N (J₀ Fin.zero) I₀ J₀ nz₀) N NP.≤-refl b

  greedy-minor : ∃ λ (I : Fin N → Fin (m ℕ.* 2)) → det (λ a b → W (I a) (Jk N b)) ≢ + 0
  greedy-minor = GS.State.rows stageN , nz
    where
    nz : det (λ a b → W (GS.State.rows stageN a) (Jk N b)) ≢ + 0
    nz z = GS.State.nonzero stageN (trans (det-cong (λ a b → cong (W (GS.State.rows stageN a)) (stageN-cols b))) z)

  -- (d2) For every row selection I with a nonzero minor on the greedy columns,
  --      Σ_{k<N} (g_k − ℓ_k) ≤ v(det W_{I,c}).
  greedy-valuation : ∀ (I : Fin N → Fin (m ℕ.* 2)) → det (λ a b → W (I a) (Jk N b)) ≢ + 0 →
    sumZ N (λ k′ → xW (c k′)) - sumZ N (λ k′ → D (suc k′) - D k′) ≤ + P.v (det (λ a b → W (I a) (Jk N b)))
  greedy-valuation I ne = ZP.≤-trans (proj₂ (matrix-prefix-bound N NP.≤-refl)) (ℤ.+≤+ dv≤)
    where
    dv≤ : P.v (d N) ℕ.≤ P.v (det (λ a b → W (I a) (Jk N b)))
    dv≤ = P.vmax ne (∣-trans (P.vdiv (d N)) (d-div N NP.≤-refl I))
