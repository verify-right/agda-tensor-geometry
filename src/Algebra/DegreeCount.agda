{-# OPTIONS --safe --without-K #-}
-- Degreewise dimension count of a graded coordinate module and of a product grading.
--
-- `count δ d` is the number of basis vectors of degree d. For the product grading (δ₁ ⊗ δ₂)(x) = δ₁(quotient x) + δ₂(remainder x)
-- on R^{m·p} (`Algebra.ProductGrading._⊗δ_`), `count-⊗`:
--   count (δ₁ ⊗ δ₂) d = Σ_{i < m} count δ₂ (d − δ₁ i).
-- Grouping the i by degree p gives the Künneth degree formula dim H^d = Σ_p dim H^p(C₁)·dim H^{d−p}(C₂).
module Algebra.DegreeCount where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; _+_; -_; _-_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin; combine; quotient; remainder; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Bool.Base using (Bool; if_then_else_)
open import Function.Bundles using (mk⇔)
open import Relation.Nullary.Decidable using (does-⇔)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

sumFin : ∀ n → (Fin n → ℕ) → ℕ
sumFin zero f = 0
sumFin (suc n) f = f Fin.zero ℕ.+ sumFin n (λ i → f (Fin.suc i))
  where import Data.Fin.Base as Fin

Deg : ℕ → Set
Deg n = Fin n → ℤ

-- Number of basis vectors of degree d.
count : ∀ {n} → Deg n → ℤ → ℕ
count {n} δ d = sumFin n (λ i → if does (δ i ℤP.≟ d) then 1 else 0)
  where open import Relation.Nullary.Decidable using (does)

_⊗_ : ∀ {m p} → Deg m → Deg p → Deg (m ℕ.* p)
(_⊗_ {m} {p} δ₁ δ₂) x = δ₁ (quotient p x) + δ₂ (remainder {m} p x)

open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:=_)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Nat.Properties using (+-assoc)

sumFin-↑ : ∀ m {n} (f : Fin (m ℕ.+ n) → ℕ) → sumFin (m ℕ.+ n) f ≡ sumFin m (λ i → f (i ↑ˡ n)) ℕ.+ sumFin n (λ j → f (m ↑ʳ j))
sumFin-↑ zero f = refl
sumFin-↑ (suc m) f = trans (cong (f Fin.zero ℕ.+_) (sumFin-↑ m (λ i → f (Fin.suc i)))) (sym (+-assoc (f Fin.zero) _ _))
  where import Data.Fin.Base as Fin

sumFin-combine : ∀ m {p} (f : Fin (m ℕ.* p) → ℕ) → sumFin (m ℕ.* p) f ≡ sumFin m (λ i → sumFin p (λ j → f (combine i j)))
sumFin-combine zero f = refl
sumFin-combine (suc m) {p} f = trans (sumFin-↑ p f) (cong (sumFin p (λ j → f (j ↑ˡ (m ℕ.* p))) ℕ.+_) (sumFin-combine m (λ x → f (p ↑ʳ x))))

private
  ind : ℤ → ℤ → ℕ
  ind x d = if does (x ℤP.≟ d) then 1 else 0
    where open import Relation.Nullary.Decidable using (does)

  shift⇔ : ∀ a b d → (a + b ≡ d) → (b ≡ d - a)
  shift⇔ a b d e = trans (sym (solve 2 (λ a b → (a :+ b) :- a := b) refl a b)) (cong (_- a) e)

  shift⇐ : ∀ a b d → (b ≡ d - a) → (a + b ≡ d)
  shift⇐ a b d e = trans (cong (a +_) e) (solve 2 (λ a d → a :+ (d :- a) := d) refl a d)

  ind-shift : ∀ a b d → ind (a + b) d ≡ ind b (d - a)
  ind-shift a b d = cong (λ t → if t then 1 else 0) (does-⇔ (mk⇔ (shift⇔ a b d) (shift⇐ a b d)) (a + b ℤP.≟ d) (b ℤP.≟ (d - a)))

-- The degree formula for a product grading.
count-⊗ : ∀ {m p} (δ₁ : Deg m) (δ₂ : Deg p) d → count (δ₁ ⊗ δ₂) d ≡ sumFin m (λ i → count δ₂ (d - δ₁ i))
count-⊗ {m} {p} δ₁ δ₂ d = trans (sumFin-combine m {p} (λ x → ind ((δ₁ ⊗ δ₂) x) d))
  (sumFin-cong m (λ i → sumFin-cong p (λ j → trans (cong (λ t → ind t d) (cong₂ _+_ (cong (λ w → δ₁ (proj₁ w)) (remQuot-combine {m} {p} i j)) (cong (λ w → δ₂ (proj₂ w)) (remQuot-combine {m} {p} i j)))) (ind-shift (δ₁ i) (δ₂ j) d))))
  where
  sumFin-cong : ∀ n {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sumFin n f ≡ sumFin n g
  sumFin-cong zero e = refl
  sumFin-cong (suc n) e = cong₂ ℕ._+_ (e Fin.zero) (sumFin-cong n (λ i → e (Fin.suc i)))
    where import Data.Fin.Base as Fin
