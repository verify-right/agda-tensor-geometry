{-# OPTIONS --safe --without-K #-}
-- Jet matrices T_L(A) over 𝔽₂ (`Algebra.JetToeplitz`).
--   diag(1, t²), L = 3:  T = I₃ ⊕ N², with N the nilpotent shift (one entry 1 at row 2, column 0 of the second block);
--   multiplicativity T₃(M·M) = T₃ M · T₃ M, checked on M = [[t, 1], [t², t]] by evaluating all 36 entries.
module Algebra.JetToeplitzExample where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; _∷_; []; tabulate)
open import Data.Vec.Base using (toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing; Ring)
open import Algebra.JetToeplitz isField using (T)
open import Algebra.SpecializationProfileExample using (diag12; smithEx)
import Matrix.Base (CommutativeRing.semiring polyRing) as MP
import Matrix.Base (CommutativeRing.semiring Ring) as MK

rows : ∀ {m n} → MK.Matrix m n → List (List F)
rows {m} {n} M = tabulate (λ r → tabulate (λ c → M r c))

-- diag(1, t²) mod t³: rows of I₃ ⊕ N².
diag12-T : rows (T 3 diag12) ≡
  (i ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) ∷
  (o ∷ i ∷ o ∷ o ∷ o ∷ o ∷ []) ∷
  (o ∷ o ∷ i ∷ o ∷ o ∷ o ∷ []) ∷
  (o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) ∷
  (o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) ∷
  (o ∷ o ∷ o ∷ i ∷ o ∷ o ∷ []) ∷ []
diag12-T = refl

-- T₃ (M · M) = T₃ M · T₃ M.
mul-law : rows (T 3 (smithEx MP.· smithEx)) ≡ rows (T 3 smithEx MK.· T 3 smithEx)
mul-law = refl
