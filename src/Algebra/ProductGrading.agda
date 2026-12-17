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

-- Closure of homogeneous matrices under products, sums, scaling of shifts; identity and sign matrices.
open import Matrix.Base semiring using (_·_; I)
open import Matrix.KroneckerRing R using (_⊞_)
open import Data.Fin.Base using () renaming (zero to f0; suc to fs)
open import Data.Empty using (⊥-elim)

homogM-shift : ∀ {m n} {δ : Deg n} {δ′ : Deg m} {s s′} {M : Matrix m n} → (∀ a → s a P.≡ s′ a) →
  HomogM δ δ′ s M → HomogM δ δ′ s′ M
homogM-shift {δ = δ} e hM i j ne = hM i j (λ e′ → ne (P.trans e′ (e (δ j))))

·-homogM : ∀ {m k n} {δ : Deg n} {δ′ : Deg k} {δ″ : Deg m} {s t} (A : Matrix m k) (B : Matrix k n) →
  HomogM δ′ δ″ s A → HomogM δ δ′ t B → HomogM δ δ″ (λ a → s (t a)) (A · B)
·-homogM {k = k} {δ = δ} {δ′} {δ″} {s} {t} A B hA hB i l ne = trans (sum-cong-≋ {k} term) (Matrix.Base.sum-zero semiring k)
  where
  import Matrix.Base
  term : ∀ j → A i j × B j l ≈ 0#
  term j with δ′ j ℤP.≟ t (δ l)
  ... | yes e′ = trans (*-congʳ (hA i j (λ e″ → ne (P.trans e″ (P.cong s e′))))) (zeroˡ _)
  ... | no ne′ = trans (*-congˡ (hB j l ne′)) (zeroʳ _)

⊞-homogM : ∀ {m n} {δ : Deg n} {δ′ : Deg m} {s} (A B : Matrix m n) → HomogM δ δ′ s A → HomogM δ δ′ s B → HomogM δ δ′ s (A ⊞ B)
⊞-homogM A B hA hB i j ne = trans (+-cong (hA i j ne) (hB i j ne)) (+-identityʳ 0#)

neg-homogM : ∀ {m n} {δ : Deg n} {δ′ : Deg m} {s} (A : Matrix m n) → HomogM δ δ′ s A → HomogM δ δ′ s (λ i j → - A i j)
neg-homogM A hA i j ne = trans (-‿cong (hA i j ne)) (Algebra.Properties.Ring.-0#≈0# ring)
  where import Algebra.Properties.Ring

I-homogM : ∀ {n} (δ : Deg n) → HomogM δ δ (λ a → a) I
I-homogM δ i j ne = I-off i j (λ e′ → ne (P.cong δ e′))
  where
  I-off : ∀ {m} (i j : Fin m) → ¬ i P.≡ j → I i j ≈ 0#
  I-off f0 f0 ne = ⊥-elim (ne P.refl)
  I-off f0 (fs j) ne = refl
  I-off (fs i) f0 ne = refl
  I-off (fs i) (fs j) ne = I-off i j (λ e″ → ne (P.cong fs e″))

open import Algebra.GradingSign R using (Σ)

Σ-homogM : ∀ {n} (δ : Deg n) → HomogM δ δ (λ a → a) (Σ δ)
Σ-homogM δ i j ne = trans (*-congʳ (I-homogM δ i j ne)) (zeroˡ _)

-- Graded dimensions of a product grading (numeric Künneth count):
-- #{x | (δ₁ ⊗ δ₂) x = n} = Σᵢ #{k | δ₁ i + δ₂ k = n}, i.e. βₙ = Σ_{p+q=n} β_p β_q for the reduced bases
-- (with `FieldKunneth.graded`, the reduced grading δN₁ ⊗ δN₂ counts the homology of the tensor product).
open import Lattice.IndicatorSum using (sumI; sumI-prod)

open import Data.Unit.Base using (⊤; tt)

dimension : ∀ {m} → Deg m → ℤ → ℕ
dimension δ a = sumI (λ i → δ i ℤP.≟ a) (λ _ → 1)

product-dimension : ∀ {m p} (δ₁ : Deg m) (δ₂ : Deg p) (a : ℤ) →
  dimension (δ₁ ⊗δ δ₂) a P.≡ sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → sumI (λ k → (δ₁ i +ℤ δ₂ k) ℤP.≟ a) (λ _ → 1))
product-dimension {m} {p} δ₁ δ₂ a = sumI-prod m p (λ i k → (δ₁ i +ℤ δ₂ k) ℤP.≟ a)
