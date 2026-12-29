{-# OPTIONS --safe --without-K #-}
-- Padding invariance of the primitive minor height of integer matrices.
--
-- Let B' be obtained from B (m×n) by reindexing and inserting zero columns (or rows): every column c of B'
-- is x_c·(column σ(c) of B) with x_c ∈ {0, 1}, and every column of B is used at least once.
-- Permuting, duplicating and inserting zero columns then preserves D_k and U_k (`pad-columns-gcd`,
-- `pad-columns-max`), for every k, hence the height U_k/D_k. The same holds for rows (`pad-rows-*`).
-- A k×k minor of B' either has a zero column (so is 0, `det-column-mask`) or is a minor of B with the
-- selected columns σ∘j; minors are indexed by arbitrary functions, so repeated columns contribute 0 and
-- reorderings change signs only. Both multisets of absolute values agree up to zeros (`same-minor-values`).
module Arithmetic.MinorPadding where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Nat.Base using (zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃₂; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
import Algebra.Bundles
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; det-row-scale; det-column-scale; ∏)
open import Arithmetic.TorsionDeterminantalDivisor using (minor; minors-gcd; minors-gcd-divides; minors-gcd-greatest)
open import Arithmetic.MinorProductBound using (minors-max; minors-max-≥; minors-max-least)

private variable m n m' n' : ℕ

-- Two matrices have the same k×k minors up to zeros and signs.
Covers : Matrix m' n' → Matrix m n → ℕ → Set
Covers {m'} {n'} {m} {n} A' A k = ∀ (i : Fin k → Fin m) (j : Fin k → Fin n) →
  ∃₂ λ (i' : Fin k → Fin m') (j' : Fin k → Fin n') → ∣ det (minor A i j) ∣ ≡ ∣ det (minor A' i' j') ∣

Within : Matrix m' n' → Matrix m n → ℕ → Set
Within {m'} {n'} {m} {n} A' A k = ∀ (i' : Fin k → Fin m') (j' : Fin k → Fin n') →
  ∣ det (minor A' i' j') ∣ ≡ 0 ⊎ ∃₂ λ (i : Fin k → Fin m) (j : Fin k → Fin n) → ∣ det (minor A' i' j') ∣ ≡ ∣ det (minor A i j) ∣

same-gcd : (A : Matrix m n) (A' : Matrix m' n') (k : ℕ) → Covers A' A k → Within A' A k → minors-gcd A k ≡ minors-gcd A' k
same-gcd A A' k cov win = ND.∣-antisym
  (minors-gcd-greatest A' k λ i' j' → helper (win i' j'))
  (minors-gcd-greatest A k λ i j → case (cov i j))
  where
  helper : ∀ {x} → x ≡ 0 ⊎ ∃₂ (λ i j → x ≡ ∣ det (minor A i j) ∣) → minors-gcd A k ND.∣ x
  helper (inj₁ eq) = subst (minors-gcd A k ND.∣_) (sym eq) (minors-gcd A k ND.∣0)
  helper (inj₂ (i , j , eq)) = subst (minors-gcd A k ND.∣_) (sym eq) (minors-gcd-divides A k i j)
  case : ∀ {x} → ∃₂ (λ i' j' → x ≡ ∣ det (minor A' i' j') ∣) → minors-gcd A' k ND.∣ x
  case (i' , j' , eq) = subst (minors-gcd A' k ND.∣_) (sym eq) (minors-gcd-divides A' k i' j')

same-max : (A : Matrix m n) (A' : Matrix m' n') (k : ℕ) → Covers A' A k → Within A' A k → minors-max A k ≡ minors-max A' k
same-max A A' k cov win = NP.≤-antisym
  (minors-max-least A k λ i j → case (cov i j))
  (minors-max-least A' k λ i' j' → helper (win i' j'))
  where
  helper : ∀ {x} → x ≡ 0 ⊎ ∃₂ (λ i j → x ≡ ∣ det (minor A i j) ∣) → x ≤ minors-max A k
  helper (inj₁ eq) = subst (_≤ minors-max A k) (sym eq) ℕ.z≤n
  helper (inj₂ (i , j , eq)) = subst (_≤ minors-max A k) (sym eq) (minors-max-≥ A k i j)
  case : ∀ {x} → ∃₂ (λ i' j' → x ≡ ∣ det (minor A' i' j') ∣) → x ≤ minors-max A' k
  case (i' , j' , eq) = subst (_≤ minors-max A' k) (sym eq) (minors-max-≥ A' k i' j')

------------------------------------------------------------------------
-- Masks: products of 0/1 values.

Mask : ∀ {k} → (Fin k → ℤ) → Set
Mask y = ∀ b → y b ≡ + 0 ⊎ y b ≡ + 1

mask-prod : ∀ {k} (y : Fin k → ℤ) → Mask y → ∏ y ≡ + 0 ⊎ ∏ y ≡ + 1
mask-prod {zero} y h = inj₂ refl
mask-prod {suc k} y h with h F.zero | mask-prod (λ i → y (F.suc i)) (λ i → h (F.suc i))
... | inj₁ e | _ = inj₁ (trans (cong (ℤ._* ∏ (λ i → y (F.suc i))) e) refl)
... | inj₂ e | inj₁ p = inj₁ (trans (cong (ℤ._* ∏ (λ i → y (F.suc i))) e) (trans (Z.*-identityˡ _) p))
... | inj₂ e | inj₂ p = inj₂ (trans (cong (ℤ._* ∏ (λ i → y (F.suc i))) e) (trans (Z.*-identityˡ _) p))

ones-prod : ∀ {k} (y : Fin k → ℤ) → (∀ b → y b ≡ + 1) → ∏ y ≡ + 1
ones-prod {zero} y h = refl
ones-prod {suc k} y h = trans (cong₂ ℤ._*_ (h F.zero) (ones-prod (λ i → y (F.suc i)) (λ i → h (F.suc i)))) refl

abs-mask : ∀ (d p : ℤ) → p ≡ + 0 ⊎ p ≡ + 1 → ∣ d ℤ.* p ∣ ≡ 0 ⊎ ∣ d ℤ.* p ∣ ≡ ∣ d ∣
abs-mask d p (inj₁ e) = inj₁ (trans (cong (λ q → ∣ d ℤ.* q ∣) e) (cong ∣_∣ (Z.*-zeroʳ d)))
abs-mask d p (inj₂ e) = inj₂ (cong (λ q → ∣ d ℤ.* q ∣) (trans e refl) |> λ eq → trans eq (cong ∣_∣ (Z.*-identityʳ d)))
  where open import Function using (_|>_)

------------------------------------------------------------------------
-- Columns: B'_{a,c} = B_{a,σ c}·x_c.

colpad : Matrix m n → (Fin n' → Fin n) → (Fin n' → ℤ) → Matrix m n'
colpad B σ x a c = B a (σ c) ℤ.* x c

det-colpad : (B : Matrix m n) (σ : Fin n' → Fin n) (x : Fin n' → ℤ) (k : ℕ) (i : Fin k → Fin m) (j : Fin k → Fin n') →
  det (minor (colpad B σ x) i j) ≡ det (minor B i (λ b → σ (j b))) ℤ.* ∏ (λ b → x (j b))
det-colpad B σ x k i j = det-column-scale (λ b → x (j b)) (minor B i (λ b → σ (j b)))

pad-columns : (B : Matrix m n) (σ : Fin n' → Fin n) (x : Fin n' → ℤ) (ι : Fin n → Fin n') →
  Mask x → (∀ b → σ (ι b) ≡ b) → (∀ b → x (ι b) ≡ + 1) → (k : ℕ) →
  Covers (colpad B σ x) B k × Within (colpad B σ x) B k
pad-columns B σ x ι mask σι xι k = cov , win
  where
  cov : Covers (colpad B σ x) B k
  cov i j = i , (λ b → ι (j b)) , trans (cong ∣_∣ (trans e1 (sym (Z.*-identityʳ _)))) (cong ∣_∣ (sym e3))
    where
    e1 : det (minor B i j) ≡ det (minor B i (λ b → σ (ι (j b))))
    e1 = det-cong (λ a b → cong (B (i a)) (sym (σι (j b))))
    e3 : det (minor (colpad B σ x) i (λ b → ι (j b))) ≡ det (minor B i (λ b → σ (ι (j b)))) ℤ.* + 1
    e3 = trans (det-colpad B σ x k i (λ b → ι (j b))) (cong (det (minor B i (λ b → σ (ι (j b)))) ℤ.*_) (ones-prod (λ b → x (ι (j b))) (λ b → xι (j b))))
  win : Within (colpad B σ x) B k
  win i j = go (abs-mask (det (minor B i (λ b → σ (j b)))) _ (mask-prod (λ b → x (j b)) (λ b → mask (j b))))
    where
    ev = cong ∣_∣ (det-colpad B σ x k i j)
    go : _ → _
    go (inj₁ e) = inj₁ (trans ev e)
    go (inj₂ e) = inj₂ (i , (λ b → σ (j b)) , trans ev e)

pad-columns-gcd : (B : Matrix m n) (σ : Fin n' → Fin n) (x : Fin n' → ℤ) (ι : Fin n → Fin n') →
  Mask x → (∀ b → σ (ι b) ≡ b) → (∀ b → x (ι b) ≡ + 1) → ∀ k → minors-gcd B k ≡ minors-gcd (colpad B σ x) k
pad-columns-gcd B σ x ι mask σι xι k with pad-columns B σ x ι mask σι xι k
... | cov , win = same-gcd B (colpad B σ x) k cov win

pad-columns-max : (B : Matrix m n) (σ : Fin n' → Fin n) (x : Fin n' → ℤ) (ι : Fin n → Fin n') →
  Mask x → (∀ b → σ (ι b) ≡ b) → (∀ b → x (ι b) ≡ + 1) → ∀ k → minors-max B k ≡ minors-max (colpad B σ x) k
pad-columns-max B σ x ι mask σι xι k with pad-columns B σ x ι mask σι xι k
... | cov , win = same-max B (colpad B σ x) k cov win

------------------------------------------------------------------------
-- Rows: B'_{r,c} = x_r·B_{σ r,c}.

rowpad : Matrix m n → (Fin m' → Fin m) → (Fin m' → ℤ) → Matrix m' n
rowpad B σ x r c = x r ℤ.* B (σ r) c

det-rowpad : (B : Matrix m n) (σ : Fin m' → Fin m) (x : Fin m' → ℤ) (k : ℕ) (i : Fin k → Fin m') (j : Fin k → Fin n) →
  det (minor (rowpad B σ x) i j) ≡ ∏ (λ a → x (i a)) ℤ.* det (minor B (λ a → σ (i a)) j)
det-rowpad B σ x k i j = det-row-scale (λ a → x (i a)) (minor B (λ a → σ (i a)) j)

pad-rows : (B : Matrix m n) (σ : Fin m' → Fin m) (x : Fin m' → ℤ) (ι : Fin m → Fin m') →
  Mask x → (∀ a → σ (ι a) ≡ a) → (∀ a → x (ι a) ≡ + 1) → (k : ℕ) →
  Covers (rowpad B σ x) B k × Within (rowpad B σ x) B k
pad-rows B σ x ι mask σι xι k = cov , win
  where
  cov : Covers (rowpad B σ x) B k
  cov i j = (λ a → ι (i a)) , j , trans (cong ∣_∣ (trans e1 (sym (Z.*-identityˡ _)))) (cong ∣_∣ (sym e3))
    where
    e1 : det (minor B i j) ≡ det (minor B (λ a → σ (ι (i a))) j)
    e1 = det-cong (λ a b → cong (λ r → B r (j b)) (sym (σι (i a))))
    e3 : det (minor (rowpad B σ x) (λ a → ι (i a)) j) ≡ + 1 ℤ.* det (minor B (λ a → σ (ι (i a))) j)
    e3 = trans (det-rowpad B σ x k (λ a → ι (i a)) j) (cong (ℤ._* det (minor B (λ a → σ (ι (i a))) j)) (ones-prod (λ a → x (ι (i a))) (λ a → xι (i a))))
  win : Within (rowpad B σ x) B k
  win i j = go (abs-mask (det (minor B (λ a → σ (i a)) j)) _ (mask-prod (λ a → x (i a)) (λ a → mask (i a))))
    where
    ev = trans (cong ∣_∣ (det-rowpad B σ x k i j)) (cong ∣_∣ (Z.*-comm (∏ (λ a → x (i a))) (det (minor B (λ a → σ (i a)) j))))
    go : _ → _
    go (inj₁ e) = inj₁ (trans ev e)
    go (inj₂ e) = inj₂ ((λ a → σ (i a)) , j , trans ev e)

pad-rows-gcd : (B : Matrix m n) (σ : Fin m' → Fin m) (x : Fin m' → ℤ) (ι : Fin m → Fin m') →
  Mask x → (∀ a → σ (ι a) ≡ a) → (∀ a → x (ι a) ≡ + 1) → ∀ k → minors-gcd B k ≡ minors-gcd (rowpad B σ x) k
pad-rows-gcd B σ x ι mask σι xι k with pad-rows B σ x ι mask σι xι k
... | cov , win = same-gcd B (rowpad B σ x) k cov win

pad-rows-max : (B : Matrix m n) (σ : Fin m' → Fin m) (x : Fin m' → ℤ) (ι : Fin m → Fin m') →
  Mask x → (∀ a → σ (ι a) ≡ a) → (∀ a → x (ι a) ≡ + 1) → ∀ k → minors-max B k ≡ minors-max (rowpad B σ x) k
pad-rows-max B σ x ι mask σι xι k with pad-rows B σ x ι mask σι xι k
... | cov , win = same-max B (rowpad B σ x) k cov win
