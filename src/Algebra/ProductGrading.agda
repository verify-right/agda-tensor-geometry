{-# OPTIONS --safe --without-K #-}
-- Homogeneity of matrices and of Kronecker products.
--
-- A matrix M is homogeneous with shift s (`HomogM δ δ′ s M`) if M i j = 0 whenever δ′ i ≠ s (δ j). This is
-- equivalent to homogeneity of the linear map it induces (`act-homog`, `matrixOf-homog`). On R^{m·p} the product
-- grading is (δ₁ ⊗ δ₂)(i, k) = δ₁ i + δ₂ k (`_⊗δ_`, via `Data.Fin.Base.quotient`/`remainder`). If A, B are homogeneous
-- with shifts s, t and u (a + b) = s a + t b, then A ⊗ B is homogeneous with shift u (`⊗-homog`).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ProductGrading {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (_*_)
open CommutativeRing R using () renaming (_*_ to _×_)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; quotient; remainder)
open import Data.Integer.Base using (ℤ) renaming (_+_ to _+ℤ_)
import Data.Integer.Properties as ℤP
open import Relation.Nullary using (yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.Kronecker commutativeSemiring using (_⊗_)
open import Algebra.Properties.Semiring.Sum semiring using (sum-cong-≋)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_)
open import Algebra.MatrixContraction R using (V; act)
open import Algebra.LinearMap R using (matrixOf; e)
open import Algebra.Graded R using (Deg; Homog; Supp)
open import Algebra.GradingSign R using (e-supp)

HomogM : ∀ {m n} → Deg n → Deg m → (ℤ → ℤ) → Matrix m n → Set ℓ
HomogM δ δ′ s M = ∀ i j → ¬ δ′ i P.≡ s (δ j) → M i j ≈ 0#

act-homog : ∀ {m n} {δ : Deg n} {δ′ : Deg m} {s} (M : Matrix m n) → HomogM δ δ′ s M → Homog δ δ′ s (act M)
act-homog {n = n} {δ} {δ′} {s} M hM a x sx i ne =
  trans (sum-cong-≋ {n} term) (Matrix.Base.sum-zero semiring n)
  where
  import Matrix.Base
  term : ∀ j → M i j × x j ≈ 0#
  term j with δ j ℤP.≟ a
  ... | yes P.refl = trans (*-congʳ (hM i j ne)) (zeroˡ _)
  ... | no ne′ = trans (*-congˡ (sx j ne′)) (zeroʳ _)

matrixOf-homog : ∀ {m n} {δ : Deg n} {δ′ : Deg m} {s} (f : AddMap (V n) (V m)) → Homog δ δ′ s f → HomogM δ δ′ s (matrixOf f)
matrixOf-homog {δ = δ} f hf i j ne = hf (δ j) (e j) (e-supp δ j) i ne

_⊗δ_ : ∀ {m p} → Deg m → Deg p → Deg (m * p)
(_⊗δ_ {m} {p} δ₁ δ₂) x = δ₁ (quotient p x) +ℤ δ₂ (remainder {m} p x)

⊗-homog : ∀ {m n p q} {δ₁ : Deg n} {δ₁′ : Deg m} {δ₂ : Deg q} {δ₂′ : Deg p} {s t u : ℤ → ℤ}
  (A : Matrix m n) (B : Matrix p q) → HomogM δ₁ δ₁′ s A → HomogM δ₂ δ₂′ t B →
  (∀ a b → u (a +ℤ b) P.≡ s a +ℤ t b) → HomogM (δ₁ ⊗δ δ₂) (δ₁′ ⊗δ δ₂′) u (A ⊗ B)
⊗-homog {m} {n} {p} {q} {δ₁} {δ₁′} {δ₂} {δ₂′} {s} {t} {u} A B hA hB shift x y ne
  with δ₁′ (quotient p x) ℤP.≟ s (δ₁ (quotient q y))
... | no ne₁ = trans (*-congʳ (hA _ _ ne₁)) (zeroˡ _)
... | yes e₁ with δ₂′ (remainder {m} p x) ℤP.≟ t (δ₂ (remainder {n} q y))
...   | no ne₂ = trans (*-congˡ (hB _ _ ne₂)) (zeroʳ _)
...   | yes e₂ = Data.Empty.⊥-elim (ne (P.trans (P.cong₂ _+ℤ_ e₁ e₂) (P.sym (shift _ _))))
  where import Data.Empty
