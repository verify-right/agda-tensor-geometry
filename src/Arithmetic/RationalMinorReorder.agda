{-# OPTIONS --safe --without-K #-}
-- Reordering rows or columns of a rational square matrix multiplies its determinant by a unit u with u² = 1.
--
-- Results, for N an n × n matrix over ℚ.
--   * `rows-det`: for every σ : Fin n → Fin n, det (N ∘ σ on rows) = det Pσ · det N, where Pσ = rowsAt σ
--     (`Matrix.Selection.select-rows`, `Matrix.Determinant.det-mul`).
--   * `cols-det`: the same for columns, by `det-transpose`.
--   * `unit-square`: if σ is injective then det Pσ · det Pσ = 1. Proof: det Pσ · det Qσ = det (Pσ · Qσ) = det I = 1
--     (`rowsAt-colsAt`), and Qσ = Pσᵀ up to the symmetry of I, so det Qσ = det Pσ.
--   * `unit-cancel`: u² = 1 and u·x = 0 give x = 0.
--   * `dup-rows`: two equal rows (at positions i ≠ j) give det N = 0. Proof: an injective σ, a product of two
--     transpositions, moves the rows to positions 0 and 1; the alternating law of `Matrix.Determinant.Base.D`
--     (`Algebra.Alternating.adjacent-zero`) kills the reordered determinant, and `unit-cancel` transfers this to N.
--   * `zero-row`: a zero row gives det N = 0 (`det-row-scale`).
-- Only injectivity of σ is used; signs of permutations are not computed.
module Arithmetic.RationalMinorReorder where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation.Components using (transpose; transpose-transpose; transpose[i,j,i]≡j; transpose-inverse)
open import Data.Vec.Base using (Vec; _∷_; tabulate; lookup)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Q
import Data.Rational.Properties as QP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) using (Matrix; _·_; _ᵀ; I)
open import Matrix.Selection (CommutativeRing.semiring QP.+-*-commutativeRing) using (rowsAt; colsAt; select-rows; rowsAt-colsAt)
open import Matrix.Identity (CommutativeRing.semiring QP.+-*-commutativeRing) using (I-sym)
open import Matrix.Determinant QP.+-*-commutativeRing using (det; det-cong; det-mul; det-identity; D; D-alternating; det-row-scale; ∏)
open import Matrix.Determinant.Transpose QP.+-*-commutativeRing using (det-transpose)
open import Matrix.Determinant.Block QP.+-*-commutativeRing using (D-cong)
open import Algebra.Alternating QP.+-*-commutativeRing using (adjacent-zero; here)

------------------------------------------------------------------------
-- Reordering.

rows-det : ∀ {n} (σ : Fin n → Fin n) (N : Matrix n n) → det (λ i j → N (σ i) j) ≡ det (rowsAt σ) Q.* det N
rows-det σ N = trans (det-cong (λ i j → sym (select-rows σ N i j))) (det-mul (rowsAt σ) N)

cols-det : ∀ {n} (σ : Fin n → Fin n) (N : Matrix n n) → det (λ i j → N i (σ j)) ≡ det (rowsAt σ) Q.* det N
cols-det σ N = trans (sym (det-transpose (λ i j → N i (σ j))))
  (trans (rows-det σ (N ᵀ)) (cong (det (rowsAt σ) Q.*_) (det-transpose N)))

unit-square : ∀ {n} (σ : Fin n → Fin n) → (∀ {i j} → σ i ≡ σ j → i ≡ j) → det (rowsAt σ) Q.* det (rowsAt σ) ≡ 1ℚ
unit-square {n} σ inj = trans (cong (det (rowsAt σ) Q.*_) (sym cols))
  (trans (sym (det-mul (rowsAt σ) (colsAt σ))) (trans (det-cong (rowsAt-colsAt σ inj)) (det-identity n)))
  where
  cols : det (colsAt σ) ≡ det (rowsAt σ)
  cols = trans (det-cong (λ i j → I-sym i (σ j))) (det-transpose (rowsAt σ))

unit-cancel : ∀ {u x} → u Q.* u ≡ 1ℚ → u Q.* x ≡ 0ℚ → x ≡ 0ℚ
unit-cancel {u} {x} uu ux = trans (sym (QP.*-identityˡ x)) (trans (cong (Q._* x) (sym uu))
  (trans (QP.*-assoc u u x) (trans (cong (u Q.*_) ux) (QP.*-zeroʳ u))))

------------------------------------------------------------------------
-- Transpositions.

transpose-inj : ∀ {n} (a b : Fin n) {x y} → transpose a b x ≡ transpose a b y → x ≡ y
transpose-inj a b e = trans (sym (transpose-transpose e)) (transpose-transpose refl)

transpose-other : ∀ {n} (a b k : Fin n) → k ≢ a → k ≢ b → transpose a b k ≡ k
transpose-other a b k ka kb with k ≟ a
... | yes e = ⊥-elim (ka e)
... | no _ with k ≟ b
...   | yes e = ⊥-elim (kb e)
...   | no _ = refl

------------------------------------------------------------------------
-- Vanishing determinants.

private
  adjacent-det : ∀ {n} (M : Matrix (suc (suc n)) (suc (suc n))) → (∀ l → M (fs fz) l ≡ M fz l) → det M ≡ 0ℚ
  adjacent-det {n} M e = trans (D-cong (tabulate M) (M fz ∷ M fz ∷ tabulate (λ i → M (fs (fs i)))) same)
    (adjacent-zero {X = Fin (suc (suc n)) → ℚ} {G = D} (D-alternating {m = suc (suc n)} (suc (suc n))) (here (M fz) (tabulate (λ i → M (fs (fs i))))))
    where
    same : ∀ i l → lookup (tabulate M) i l ≡ lookup (M fz ∷ M fz ∷ tabulate (λ i → M (fs (fs i)))) i l
    same fz l = refl
    same (fs fz) l = e l
    same (fs (fs i)) l = refl

dup-rows : ∀ {n} (N : Matrix n n) (i j : Fin n) → i ≢ j → (∀ l → N i l ≡ N j l) → det N ≡ 0ℚ
dup-rows {zero} N () j ij e
dup-rows {suc zero} N fz fz ij e = ⊥-elim (ij refl)
dup-rows {suc (suc n)} N i j ij e = unit-cancel {det (rowsAt σ)} {det N} (unit-square σ σ-inj) (trans (sym (rows-det σ N)) (adjacent-det (λ x y → N (σ x) y) rows01))
  where
  τ1 = transpose fz i
  p = transpose i fz j
  τ1p : τ1 p ≡ j
  τ1p = transpose-inverse fz i
  p≢0 : p ≢ fz
  p≢0 e′ = ij (trans (sym (transpose[i,j,i]≡j fz i)) (trans (cong τ1 (sym e′)) τ1p))
  τ2 = transpose (fs fz) p
  σ : Fin (suc (suc n)) → Fin (suc (suc n))
  σ k = τ1 (τ2 k)
  σ-inj : ∀ {x y} → σ x ≡ σ y → x ≡ y
  σ-inj e′ = transpose-inj (fs fz) p (transpose-inj fz i e′)
  σ0 : σ fz ≡ i
  σ0 = trans (cong τ1 (transpose-other (fs fz) p fz (λ ()) (λ e′ → p≢0 (sym e′)))) (transpose[i,j,i]≡j fz i)
  σ1 : σ (fs fz) ≡ j
  σ1 = trans (cong τ1 (transpose[i,j,i]≡j (fs fz) p)) τ1p
  rows01 : ∀ l → N (σ (fs fz)) l ≡ N (σ fz) l
  rows01 l = trans (cong (λ r → N r l) σ1) (trans (sym (e l)) (cong (λ r → N r l) (sym σ0)))

zero-row : ∀ {n} (N : Matrix n n) (a : Fin n) → (∀ l → N a l ≡ 0ℚ) → det N ≡ 0ℚ
zero-row {n} N a z = trans (det-cong same) (trans (det-row-scale x N) (trans (cong (Q._* det N) prod0) (QP.*-zeroˡ (det N))))
  where
  x : Fin n → ℚ
  x i with i ≟ a
  ... | yes _ = 0ℚ
  ... | no _ = 1ℚ
  same : ∀ i l → N i l ≡ x i Q.* N i l
  same i l with i ≟ a
  ... | yes refl = trans (z l) (sym (QP.*-zeroˡ (N i l)))
  ... | no _ = sym (QP.*-identityˡ (N i l))
  prod0 : ∏ x ≡ 0ℚ
  prod0 = prod-zero x a x0
    where
    x0 : x a ≡ 0ℚ
    x0 with a ≟ a
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne refl)
    prod-zero : ∀ {m} (f : Fin m → ℚ) (b : Fin m) → f b ≡ 0ℚ → ∏ f ≡ 0ℚ
    prod-zero f fz e = trans (cong (Q._* ∏ (λ i → f (fs i))) e) (QP.*-zeroˡ (∏ (λ i → f (fs i))))
    prod-zero f (fs b) e = trans (cong (f fz Q.*_) (prod-zero (λ i → f (fs i)) b e)) (QP.*-zeroʳ (f fz))
