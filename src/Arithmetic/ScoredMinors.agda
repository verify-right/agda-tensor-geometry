{-# OPTIONS --safe --without-K #-}
-- Evaluate each objective on exactly the same nonzero minors. A score is
-- a column sum plus an adjustment depending on the row and column shifts
-- and the determinant. The empty adjustment vanishes at determinant one.
module Arithmetic.ScoredMinors where

open import Data.Nat.Base using (ℕ; suc; zero; z≤n) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; 0ℤ; +_; _+_; _-_; _≤_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; cong; cong₂; refl; trans; sym; subst)
open import Relation.Nullary using (yes; no; Dec)
open import Data.Empty using (⊥-elim)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.PrefixMatrixBound using (best-minor; wsum-cong)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.GreedyGrades using (Grades)
open import Finite.SumZ using (sumZ)
open import HN.LayerCake using (tel)

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ)
         (h : Fin m → ℤ) (c : Fin n → ℤ) where

  score : (ℤ → ℤ → ℤ → ℤ) → ∀ {k} → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
  score f I J = wsum (λ b → x (J b)) +
    f (wsum (λ a → h (I a))) (wsum (λ b → c (J b))) (det (λ a b → A (I a) (J b)))

  module Optimize {r : ℕ} (G : Grades A x r) (f : ℤ → ℤ → ℤ → ℤ)
                  (empty : f 0ℤ 0ℤ (+ 1) ≡ 0ℤ) where
    private
      sc : ∀ {k} → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
      sc = score f

      respects : ∀ {k} {I I′ : Fin k → Fin m} {J J′ : Fin k → Fin n} →
        (∀ a → I a ≡ I′ a) → (∀ b → J b ≡ J′ b) → sc I J ≡ sc I′ J′
      respects {I = I} {J = J} ei ej =
        cong₂ _+_ (wsum-cong (λ b → cong x (ej b)))
          (cong₂ (λ z d → z d)
            (cong₂ f (wsum-cong (λ a → cong h (ei a))) (wsum-cong (λ b → cong c (ej b))))
            (det-cong (λ a b → cong₂ A (ei a) (ej b))))

      Max : ℕ → ℤ → Set
      Max k s = (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) →
                  det (λ a b → A (I a) (J b)) ≢ 0ℤ × sc I J ≡ s)
              × (∀ (I : Fin k → Fin m) (J : Fin k → Fin n) →
                  det (λ a b → A (I a) (J b)) ≢ 0ℤ → sc I J ≤ s)

      choose : ∀ k → k ≤ₙ r → ∃ (Max k)
      choose k le = optimum (Grades.attain G k le)
        where
        optimum : (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) →
          det (λ a b → A (I a) (J b)) ≢ 0ℤ × wsum (λ b → x (J b)) ≡ sumZ k (Grades.g G)) → ∃ (Max k)
        optimum (I , J , nz , _) with best-minor A k sc respects (I , J , nz)
        ... | R , C , ne , hi = sc R C , (R , C , ne , refl) , hi

      select : ∀ k → Dec (k ≤ₙ r) → ℤ
      select k (yes le) = proj₁ (choose k le)
      select k (no _) = 0ℤ

    abstract
      D : ℕ → ℤ
      D k = select k (k N.≤? r)

      private
        optimal : ∀ k → k ≤ₙ r → Max k (D k)
        optimal k le with k N.≤? r
        ... | yes p = proj₂ (choose k p)
        ... | no bad = ⊥-elim (bad le)

    grade : ℕ → ℤ
    grade k = D (suc k) - D k

    private
      initial : D 0 ≡ 0ℤ
      initial with proj₁ (optimal 0 z≤n)
      ... | I , J , _ , e = trans (sym e) (trans (Z.+-identityˡ _) empty)

    prefix : ∀ k → sumZ k grade ≡ D k
    prefix k = trans (tel D k) (trans (cong (D k -_) initial) (Z.+-identityʳ _))

    attained : ∀ k → k ≤ₙ r → ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) →
      det (λ a b → A (I a) (J b)) ≢ 0ℤ × score f I J ≡ sumZ k grade
    attained k le = proj₁ (subst (Max k) (sym (prefix k)) (optimal k le))

    dominates : ∀ k → k ≤ₙ r → ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) →
      det (λ a b → A (I a) (J b)) ≢ 0ℤ → score f I J ≤ sumZ k grade
    dominates k le = proj₂ (subst (Max k) (sym (prefix k)) (optimal k le))
