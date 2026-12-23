{-# OPTIONS --safe --without-K #-}
-- Rank loss modulo p from a Smith certificate, and the rank form of the cleared rank-drop bound.
--
-- Let U·A·V = D be a Smith certificate (`Integer.Smith.Result`) with r pivots d₁,…,d_r. For a prime p = k + 2 the
-- reductions U, V stay invertible over 𝔽_p (`Arithmetic.ModPMatrix`), so rank(A mod p) = rank(D mod p)
-- (`Arithmetic.RankInvariance.rank-sandwich`), and `Arithmetic.SmithModPNullity.rank-diagonal` gives
--     `rank-mod`:   rank(A mod p) + #{j : p ∣ d_j} = r.
-- Hence for distinct primes qs the exact budget b = ∏ p^{#{j : p ∣ d_j}} of `Arithmetic.RankDrop` equals
-- ∏ p^{r − rank(A mod p)} (`rank-budget≡budget`), and `rank-drop-rank` restates `RankDrop.rank-drop`:
--     r^r · b² ≤ T^r,   b = ∏_{p ∈ qs} p^{r − rank(A mod p)},
-- for any nonzero r×r minor of A, T = Σ A(i,j)².
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
open import Integer.Smith using (Result)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) as ZM
module Arithmetic.RankDropModP {m n} {A : ZM.Matrix m n} (s : Result A) where

open import Data.Nat.Base using (suc; _+_; _∸_; _*_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Integer.Base using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
import Matrix.Equivalence ZP.+-*-commutativeRing as EQ
open EQ using (left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.Saturation using (pivots)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.PrimeBudget using (Primes; budget; base)
open import Arithmetic.RankDrop using (pivotVec; count; module Selected)
open import Algebra.SelectedSum using (Injective)
open import Arithmetic.SmithAMGM using (module Bound)

private
  eqv = Result.equivalent s
  nrm = Result.normal s
  ds = pivotVec nrm
  r = pivots nrm

-- The rank of A mod p, for p = k + 2 prime.
module Modulo (k : ℕ) (prime : Prime (modulus k)) where
  open import Arithmetic.FinPrimeField k prime using (isCommutativeRing; inverse; nontrivial)
  open import Arithmetic.ModPHom k prime using (modp)
  open import Arithmetic.ModPMatrix k prime using (reduce-matrix; reduce-·; reduce-I)
  open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (module Solve; dot)
  open import LinearAlgebra.ImageCount isCommutativeRing inverse nontrivial using (_∙_)
  open import LinearAlgebra.RankTranspose isCommutativeRing inverse nontrivial using (rank-cong; Id)
  open import Arithmetic.RankInvariance isCommutativeRing inverse nontrivial using (rank-sandwich; ∙-congˡ)
  open import Arithmetic.SmithModPNullity k prime using (rank-diagonal)

  rank-mod : ℕ
  rank-mod = Solve.rank (reduce-matrix A)

  private
    U = left-factor eqv
    V = right-factor eqv
    lu = left-invertible eqv
    ru = right-invertible eqv
    A′ = reduce-matrix A

    UU : ∀ i j → (reduce-matrix (EQ.inverse lu) ∙ reduce-matrix U) i j ≡ Id m i j
    UU i j = trans (sym (reduce-· (EQ.inverse lu) U i j)) (trans (cong modp (EQ.left lu i j)) (reduce-I i j))

    VV : ∀ i j → (reduce-matrix V ∙ reduce-matrix (EQ.inverse ru)) i j ≡ Id n i j
    VV i j = trans (sym (reduce-· V (EQ.inverse ru) i j)) (trans (cong modp (EQ.right ru i j)) (reduce-I i j))

    -- (U′·A′)·V′ = D mod p entrywise.
    sandwich : ∀ i j → ((reduce-matrix U ∙ A′) ∙ reduce-matrix V) i j ≡ reduce-matrix (Result.D s) i j
    sandwich i j = trans (sym (trans (reduce-· (U ZM.· A) V i j) (∙-congˡ (reduce-matrix V) (reduce-· U A) i j)))
      (cong modp (certificate eqv i j))

  rank-mod+count : rank-mod + count (modulus k) ds ≡ r
  rank-mod+count = trans (cong (λ w → w + count (modulus k) ds)
    (trans (sym (rank-sandwich (reduce-matrix U) (reduce-matrix (EQ.inverse lu)) (reduce-matrix V)
      (reduce-matrix (EQ.inverse ru)) A′ UU VV)) (rank-cong sandwich)))
    (rank-diagonal nrm)

  rank-deficiency : r ∸ rank-mod ≡ count (modulus k) ds
  rank-deficiency = trans (cong (λ w → w ∸ rank-mod) (sym rank-mod+count)) (NP.m+n∸m≡n rank-mod (count (modulus k) ds))

-- ∏_{p ∈ qs} p^{r − rank(A mod p)}
rank-budget : ∀ {qs} → Primes qs → ℕ
rank-budget [] = 1
rank-budget {q ∷ qs} (pp ∷ ps) = base q ^ (r ∸ Modulo.rank-mod q pp) * rank-budget ps

rank-budget≡budget : ∀ {qs} (ps : Primes qs) → rank-budget ps ≡ budget (λ q → count (base q) ds) qs
rank-budget≡budget [] = refl
rank-budget≡budget {q ∷ qs} (pp ∷ ps) =
  cong₂ _*_ (cong (base q ^_) (Modulo.rank-deficiency q pp)) (rank-budget≡budget ps)

module Selected′ (i : Fin r → Fin m) (j : Fin r → Fin n) (inj-i : Injective i) (inj-j : Injective j) where
  open Bound A i j inj-i inj-j using (T; M)
  open Selected s i j inj-i inj-j using (rank-drop)

  -- RD-1: r^r · b² ≤ T^r with b = ∏_p p^{r − rank(A mod p)}, for any nonzero r × r minor.
  rank-drop-rank : ∀ {qs} (ps : Primes qs) → Unique qs → det M ≢ + 0 → r ^ r * (rank-budget ps * rank-budget ps) ≤ T ^ r
  rank-drop-rank ps us ne = subst (λ b → r ^ r * (b * b) ≤ T ^ r) (sym (rank-budget≡budget ps))
    (rank-drop ps us ne)
