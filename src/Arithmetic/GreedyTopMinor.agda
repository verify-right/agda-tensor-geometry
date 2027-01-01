{-# OPTIONS --safe --without-K #-}
-- Top-minor telescoping for the local profile of an integer matrix.
--
-- Setting. A is an integer m × n matrix, x scores its columns, and G are greedy grades g_k with a
-- nonzero greedy r-minor (`Arithmetic.GreedyGrades.grades`). At the place p = q + 2 and valuation
-- penalty t, D_k is the largest value of Σ_{b} x(J b) − t·v_p(det A_{I,J}) over nonzero k-minors, and
-- λ_k = D_{k+1} − D_k is the local profile (`Arithmetic.LocalMinorGrades.Local.grade`).
-- Results, for k ≤ r and any rows I and columns J with Δ = det A_{I,J} ≠ 0 and Σ_b x(J b) = Σ_{i<k} g_i:
--   `loss-lower`: 0 ≤ Σ_{i<k} (g_i − λ_i);
--   `loss-upper`: Σ_{i<k} (g_i − λ_i) ≤ t·v_p(Δ).
-- Any column selection of maximal score works, not only the greedy one, and any rows with nonzero
-- minor; a minor of smaller valuation gives a sharper bound. Proof: the minor (I, J) is a candidate for D_k,
-- so Σ g − t·v_p(Δ) ≤ D_k = Σ_{i<k} λ_i; the lower bound is `Local.prefix-upper` (λ_i ≤ g_i).
-- `budget-loss` combines all primes of a finite list of distinct primes with the same Δ:
--     Π_q (q+2)^{Σ_{i<k}(g_i − λ_{q,i})} ≤ |Δ|^t,
-- which is the statement Σ_p log p Σ_i (g_i − λ_{p,i}) ≤ t log |Δ| without logarithms. It uses
-- `Arithmetic.PrimeBudgetBound.chebyshev` (Π_q p^{v_p(n)} ≤ |n|).
-- No concavity of the profile and no compatible choice of minors across primes is used.
module Arithmetic.GreedyTopMinor where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -_; _+_; _-_; 0ℤ; _≤_)
import Data.Integer.Properties as Z
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Finite.SumZ using (sumZ)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Arithmetic.PrimeBudget using (Primes; base; budget)
open import Arithmetic.PrimeBudgetBound using (chebyshev)
open import Arithmetic.PrimeLogLedger using (ord)
open import Arithmetic.WeightedMinorMatrixBridge using (vp-div)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.GreedyGrades using (Grades)
open import Arithmetic.LocalMinorGrades using (module Local)

module _ {m n r : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (G : Grades A x r) (t : ℕ) where
  open Grades G using (g)

  -- The loss Σ_{i<k} (g_i − λ_{q,i}) at the place q.
  loss : ℕ → ℕ → ℤ
  loss q k = sumZ k g - sumZ k (Local.grade A x G q t)

  loss-lower : ∀ q k → k ≤ₙ r → 0ℤ ≤ loss q k
  loss-lower q k le = Z.i≤j⇒0≤j-i (Local.prefix-upper A x G q t k le)

  loss-upper : ∀ q k → k ≤ₙ r → ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) →
    det (λ a b → A (I a) (J b)) ≢ 0ℤ → wsum (λ b → x (J b)) ≡ sumZ k g →
    loss q k ≤ + (t * ord q (det (λ a b → A (I a) (J b))))
  loss-upper q k le I J ne e = swap {sumZ k g} {sumZ k (Local.grade A x G q t)}
    (subst (λ s → s - c ≤ sumZ k (Local.grade A x G q t)) e (Local.dominates A x G q t k le I J ne))
    where
    c = + (t * ord q (det (λ a b → A (I a) (J b))))
    swap : ∀ {s d} → s - c ≤ d → s - d ≤ c
    swap {s} {d} h = Z.≤-trans (Z.≤-reflexive (eq s d c))
      (Z.≤-trans (Z.+-monoˡ-≤ (c - d) h) (Z.≤-reflexive (eq′ d c)))
      where
      open import Data.Integer.Tactic.RingSolver using (solve-∀)
      eq : ∀ s d c → s - d ≡ s - c + (c - d)
      eq = solve-∀
      eq′ : ∀ d c → d + (c - d) ≡ c
      eq′ = solve-∀

-- Multiplicative form of Σ_q log(q+2)·e_q.
private
  budget-mono : ∀ {e f : ℕ → ℕ} qs → All (λ q → e q ≤ₙ f q) qs → budget e qs ≤ₙ budget f qs
  budget-mono [] _ = N.≤-refl
  budget-mono {e} {f} (q ∷ qs) (h All.∷ hs) = N.*-mono-≤ (N.^-monoʳ-≤ (base q) h) (budget-mono qs hs)

  budget-pow : ∀ e t qs → budget (λ q → t * e q) qs ≡ budget e qs ^ t
  budget-pow e t [] = sym (N.^-zeroˡ t)
  budget-pow e t (q ∷ qs) = trans (cong₂* (trans (cong (base q ^_) (N.*-comm t (e q))) (sym (N.^-*-assoc (base q) (e q) t)))
    (budget-pow e t qs)) (sym (N.^-distribʳ-* t (base q ^ e q) (budget e qs)))
    where
    cong₂* : ∀ {a b c d} → a ≡ b → c ≡ d → a * c ≡ b * d
    cong₂* refl refl = refl

-- One nonzero top minor Δ pays for the losses at all listed primes at once.
budget-loss : ∀ {m n r} (A : Matrix m n) (x : Fin n → ℤ) (G : Grades A x r) (t k : ℕ) → k ≤ₙ r →
  (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ 0ℤ →
  wsum (λ b → x (J b)) ≡ sumZ k (Grades.g G) →
  ∀ {qs} → Primes qs → Unique qs →
  budget (λ q → ∣ loss A x G t q k ∣) qs ≤ₙ ∣ det (λ a b → A (I a) (J b)) ∣ ^ t
budget-loss A x G t k le I J ne e {qs} ps us =
  N.≤-trans (budget-mono qs (All.universal each qs))
    (N.≤-trans (N.≤-reflexive (budget-pow (λ q → ord q Δ) t qs))
      (N.^-monoˡ-≤ t (chebyshev (λ q → ord q Δ) ne ps us (All.universal (λ q → vp-div (base q) ∣ Δ ∣) qs))))
  where
  Δ = det (λ a b → A (I a) (J b))
  each : ∀ q → ∣ loss A x G t q k ∣ ≤ₙ t * ord q Δ
  each q = Z.drop‿+≤+ (Z.≤-trans (Z.≤-reflexive (Z.0≤i⇒+∣i∣≡i (loss-lower A x G t q k le)))
    (loss-upper A x G t q k le I J ne e))
