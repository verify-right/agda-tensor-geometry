{-# OPTIONS --safe --without-K #-}
-- Minors of a fixed column selection under left multiplication.
--
-- Let L be an integer m′ × m matrix, A an integer m × n matrix, and J a selection of k columns. Then:
--   `transfer`: if d divides every k-minor of A on the columns J, it divides every k-minor of L·A on J.
--     Proof: Cauchy–Binet, det (L·A)_{I,J} = Σ_K w_K · det L_{I,K} · det A_{K,J} (`cauchy-binet-minor`).
--   `back`: for square L, if d divides every k-minor of L·A on J, then d divides det(L)^k · det A_{I,J}.
--     Proof: coadj(L)·L = det L · I (`Matrix.CoAdjugate.left-coadjugate`), so coadj(L)·(L·A) = det L · A;
--     apply `transfer` to coadj L and take the factor det(L)^k out of the rows (`det-row-scale`).
-- So the gcd of the k-minors on J of L·A lies between that of A and det(L)^k times it.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2 (Binet–Cauchy formula).
module Arithmetic.LeftFrameMinors where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; _*_; _^_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣n⇒∣m*n; *-monoʳ-∣)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; I; ·-assoc; ·-cong)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; ∏; det-row-scale)
open import Matrix.CoAdjugate Z.+-*-commutativeRing using (coadj; left-coadjugate)
open import Matrix.GramProjector Z.+-*-commutativeRing using (_⋆_; scalar-left)
open import Integer.SmithPrefix using (box-div)
open import Arithmetic.MinorProductBound using (cauchy-binet-minor)
open import Arithmetic.TorsionDeterminantalDivisor using (minor)
open import Matrix.CauchyBinet Z.+-*-commutativeRing using (increasing-weight)

private
  variable m m′ n k : ℕ

transfer : (L : Matrix m′ m) (A : Matrix m n) (J : Fin k → Fin n) (d : ℤ) →
  (∀ (R : Fin k → Fin m) → d ∣ det (λ a b → A (R a) (J b))) →
  ∀ (R : Fin k → Fin m′) → d ∣ det (λ a b → (L · A) (R a) (J b))
transfer L A J d h R = subst (d ∣_) (sym (cauchy-binet-minor L A R J))
  (box-div d (λ K → increasing-weight K * (det (minor L R (lookup K)) * det (minor A (lookup K) J)))
    (λ K → ∣n⇒∣m*n (increasing-weight K) (∣n⇒∣m*n (det (minor L R (lookup K))) (h (lookup K)))))

private
  ∏-const : ∀ k (c : ℤ) → ∏ {k} (λ _ → c) ≡ c ^ k
  ∏-const zero c = refl
  ∏-const (suc k) c = cong (c *_) (∏-const k c)

  scaled : (L : Matrix m m) (A : Matrix m n) → ∀ i j → (coadj L · (L · A)) i j ≡ (det L ⋆ A) i j
  scaled L A i j = trans (sym (·-assoc (coadj L) L A i j))
    (trans (·-cong {B = A} {B′ = A} (left-coadjugate L) (λ _ _ → refl) i j) (scalar-left (det L) A i j))

back : (L : Matrix m m) (A : Matrix m n) (J : Fin k → Fin n) (d : ℤ) →
  (∀ (R : Fin k → Fin m) → d ∣ det (λ a b → (L · A) (R a) (J b))) →
  ∀ (R : Fin k → Fin m) → d ∣ det L ^ k * det (λ a b → A (R a) (J b))
back {k = k} L A J d h R = subst (d ∣_)
  (trans (det-cong (λ a b → scaled L A (R a) (J b)))
    (trans (det-row-scale (λ _ → det L) (λ a b → A (R a) (J b)))
      (cong (_* det (λ a b → A (R a) (J b))) (∏-const k (det L)))))
  (transfer (coadj L) (L · A) J d h R)
