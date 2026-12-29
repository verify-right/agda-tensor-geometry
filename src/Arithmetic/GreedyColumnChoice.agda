{-# OPTIONS --safe --without-K #-}
-- One greedy step: a highest-score column with a nonzero minor.
--
-- Given c_0, …, c_{k-1}, call a column j *good* if some selection I′ of k+1 rows has a nonzero minor on
-- the columns (j, C_0, …, C_{k-1}). If a good column exists, `choose` returns a good column j* of maximal
-- score, with a witness row selection; every column of larger score has all those minors zero. This is
-- the `maximal` field of `Arithmetic.GreedyStage.Stage` and supplies R_{k+1}.
-- Goodness is decidable by `Arithmetic.FiniteFunctionSearch.fun-any?`; the maximum is `argmax`.
module Arithmetic.GreedyColumnChoice where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base as Fin using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base as ℤ using (ℤ; +_; _<_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; _×_; ∃; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; _≢_; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.FiniteFunctionSearch using (fun-any?)
open import Arithmetic.PrefixMatrixBound using (argmax)

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (k : ℕ) (C : Fin k → Fin n) where

  -- columns (j, C_0, …, C_{k-1})
  extC : Fin n → Fin (suc k) → Fin n
  extC j fz = j
  extC j (fs b) = C b


  Good : Fin n → (Fin (suc k) → Fin m) → Set
  Good j I′ = det (λ a b → A (I′ a) (extC j b)) ≢ + 0

  good-dec : ∀ j I′ → Dec (Good j I′)
  good-dec j I′ = ¬? (det (λ a b → A (I′ a) (extC j b)) ZP.≟ + 0)

  good-ext : ∀ j (f g : Fin (suc k) → Fin m) → (∀ i → f i ≡ g i) → Good j f → Good j g
  good-ext j f g e gf z = gf (trans (det-cong {M = λ a b → A (f a) (extC j b)} {N = λ a b → A (g a) (extC j b)}
                                        (λ a b → cong-row (e a) b) ) z)
    where cong-row : ∀ {p q} → p ≡ q → ∀ b → A p (extC j b) ≡ A q (extC j b)
          cong-row Eq.refl b = Eq.refl

  good-col-dec : ∀ j → Dec (∃ λ I′ → Good j I′)
  good-col-dec j = fun-any? (Good j) (good-dec j) (good-ext j)

  choose : (∃ λ j → ∃ λ I′ → Good j I′) →
    ∃ λ j* → (∃ λ I′ → Good j* I′) × ∀ j → x j* < x j → ∀ I′ → det (λ a b → A (I′ a) (extC j b)) ≡ + 0
  choose ex with argmax x (λ j → ∃ λ I′ → Good j I′) good-col-dec ex
  ... | j* , g* , best = j* , g* , λ j lt I′ → zero-of j lt I′ (det (λ a b → A (I′ a) (extC j b)) ZP.≟ + 0)
    where
      zero-of : ∀ j → x j* < x j → ∀ I′ → Dec (det (λ a b → A (I′ a) (extC j b)) ≡ + 0) →
                det (λ a b → A (I′ a) (extC j b)) ≡ + 0
      zero-of j lt I′ (yes z) = z
      zero-of j lt I′ (no nz) = ⊥-elim (ZP.<⇒≱ lt (best j (I′ , nz)))
