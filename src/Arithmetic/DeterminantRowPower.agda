{-# OPTIONS --safe --without-K #-}
-- Row divisibility bounds the determinant: if b^eᵢ divides every entry of row i, then b^(Σᵢ eᵢ) ∣ det M.
-- Proof: M i j = b^eᵢ · N i j, so M is N with row i scaled by b^eᵢ, and `det-row-scale` gives
-- det M = (∏ᵢ b^eᵢ) · det N. This is the upper bound on v_b(det M); the Smith residue budget
-- (`Arithmetic.DeterminantBudget`) is the complementary bound from below on the Smith exponents.
-- Source: RationalAbc/Elimination/DeterminantPower.lean (alpoge-lean-deobfuscated), finite specialization to ℤ.
module Arithmetic.DeterminantRowPower where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; module _∣_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-row-scale; det-cong; ∏)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.DiagonalNecessity using (pw)

-- ∏ᵢ b^(eᵢ) = b^(Σ eᵢ).
∏-pw : ∀ {n} b (e : Fin n → ℕ) → ∏ (λ i → pw b (e i)) ≡ pw b (sumN e)
∏-pw {zero} b e = refl
∏-pw {suc n} b e = trans (cong (λ z → pw b (e fz) ℤ.* z) (∏-pw b (λ i → e (fs i))))
  (trans (sym (ZP.pos-* (b ^ e fz) (b ^ sumN (λ i → e (fs i))))) (cong ℤ.+_ (sym (NP.^-distribˡ-+-* b (e fz) (sumN (λ i → e (fs i)))))))

row-power : ∀ {n} (M : Matrix n n) b (e : Fin n → ℕ) → (∀ i j → pw b (e i) ∣ M i j) → pw b (sumN e) ∣ det M
row-power {n} M b e h = divides (det N) (trans (det-cong {n} scaled) (trans (det-row-scale (λ i → pw b (e i)) N)
  (trans (cong (λ z → z ℤ.* det N) (∏-pw b e)) (ZP.*-comm (pw b (sumN e)) (det N)))))
  where
  N : Matrix n n
  N i j = _∣_.quotient (h i j)
  scaled : ∀ i j → M i j ≡ pw b (e i) ℤ.* N i j
  scaled i j = trans (_∣_.equality (h i j)) (ZP.*-comm (N i j) (pw b (e i)))
