{-# OPTIONS --safe --without-K #-}
-- Lower bound for the p-adic valuation of an integer determinant from entrywise valuations.
--
-- The valuation filtration F k = {x | p^k ∣ x} of ℤ (any base p ≥ 1) satisfies the hypotheses of
-- `Arithmetic.DeterminantGrading.Filtration`, with a ⊑ b iff b ≤ a. If A i j is 0 or divisible by p^(rᵢ + cⱼ), then
--     p^(Σ rᵢ + Σ cⱼ) ∣ det A.                                        (`row-column-power`)
-- This generalizes `Arithmetic.DeterminantRowPower` (c = 0) and is the lower-bound half of a two-sided
-- certificate: `Arithmetic.SmithBudget` bounds v_p(det A) from above by residue-locus counts.
-- The general statement `valuation-bound` allows any weights: if every permutation term has valuation ≥ K, then p^K ∣ det A.
module Arithmetic.DeterminantValuation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
import Level
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.Determinant.Sign ZP.+-*-commutativeRing using (sort; Increasing)
open import Arithmetic.DeterminantBudget using (sumN; sumN-+)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantGrading ZP.+-*-commutativeRing

pw-+ : ∀ p a b → pw p a ℤ.* pw p b ≡ pw p (a ℕ.+ b)
pw-+ p a b = trans (sym (ZP.pos-* (p ^ a) (p ^ b))) (cong ℤ.+_ (sym (NP.^-distribˡ-+-* p a b)))

private
  mul-swap : ∀ q₁ x q₂ y → (q₁ ℤ.* x) ℤ.* (q₂ ℤ.* y) ≡ (q₁ ℤ.* q₂) ℤ.* (x ℤ.* y)
  mul-swap = solve-∀

valuation : ℕ → Filtration Level.0ℓ
valuation p = record
  { F = λ k x → pw p k ∣ x
  ; _⊑_ = λ a b → b ≤ a
  ; F-cong = λ { refl h → h }
  ; F-mono = λ {a} {b} {x} → mono {a} {b} {x}
  ; F-0 = λ k → divides (ℤ.+ 0) (sym (ZP.*-zeroˡ (pw p k)))
  ; F-1 = divides (ℤ.+ 1) refl
  ; F-+ = λ {k} {x} {y} → plus {k} {x} {y}
  ; F-neg = λ {k} {x} → neg {k} {x}
  ; F-* = λ {a} {b} {x} {y} → times {a} {b} {x} {y}
  }
  where
  mono : ∀ {a b x} → b ≤ a → pw p a ∣ x → pw p b ∣ x
  mono {a} {b} {x} le (divides q eq) with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , refl = divides (q ℤ.* pw p o) (trans eq (trans (cong (λ z → q ℤ.* z) (sym (pw-+ p b o)))
      (solve-∀′ q (pw p b) (pw p o))))
    where solve-∀′ : ∀ q x y → q ℤ.* (x ℤ.* y) ≡ (q ℤ.* y) ℤ.* x
          solve-∀′ = solve-∀
  plus : ∀ {k x y} → pw p k ∣ x → pw p k ∣ y → pw p k ∣ (x ℤ.+ y)
  plus (divides q₁ e₁) (divides q₂ e₂) = divides (q₁ ℤ.+ q₂) (trans (cong₂ ℤ._+_ e₁ e₂) (sym (ZP.*-distribʳ-+ _ q₁ q₂)))
  neg : ∀ {k x} → pw p k ∣ x → pw p k ∣ (ℤ.- x)
  neg (divides q e) = divides (ℤ.- q) (trans (cong ℤ.-_ e) (ZP.neg-distribˡ-* q _))
  times : ∀ {a b x y} → pw p a ∣ x → pw p b ∣ y → pw p (a ℕ.+ b) ∣ (x ℤ.* y)
  times {a} {b} (divides q₁ e₁) (divides q₂ e₂) = divides (q₁ ℤ.* q₂)
    (trans (cong₂ ℤ._*_ e₁ e₂) (trans (mul-swap q₁ (pw p a) q₂ (pw p b)) (cong (λ z → (q₁ ℤ.* q₂) ℤ.* z) (pw-+ p a b))))

-- Every permutation term has valuation ≥ K ⇒ p^K ∣ det A.
valuation-bound : ∀ {n} p (A : Matrix n n) (w : Fin n → Fin n → ℕ) K →
  (∀ i j → A i j ≡ ℤ.+ 0 ⊎ pw p (w i j) ∣ A i j) →
  (∀ σ → Increasing 0 (sort σ) → K ≤ sumN (λ i → w i (lookup σ i))) → pw p K ∣ det A
valuation-bound p A w K h G = det-grade (valuation p) A (λ i j k → w i j ≤ k) K entry G′
  where
  open Filtration (valuation p) using (F-mono)
  entry : ∀ i j → A i j ≡ ℤ.+ 0 ⊎ Σ ℕ (λ k → pw p k ∣ A i j × (w i j ≤ k))
  entry i j with h i j
  ... | inj₁ z = inj₁ z
  ... | inj₂ d = inj₂ (w i j , d , NP.≤-refl)
  G′ : ∀ σ ks → Increasing 0 (sort σ) → (∀ i → w i (lookup σ i) ≤ ks i) → K ≤ sumN ks
  G′ σ ks inc rel = NP.≤-trans (G σ inc) (sumN-mono (λ i → w i (lookup σ i)) ks rel)

-- Row and column weights: p^(rᵢ + cⱼ) ∣ Aᵢⱼ ⇒ p^(Σ r + Σ c) ∣ det A.
row-column-power : ∀ {n} p (A : Matrix n n) (r c : Fin n → ℕ) →
  (∀ i j → A i j ≡ ℤ.+ 0 ⊎ pw p (r i ℕ.+ c j) ∣ A i j) → pw p (sumN r ℕ.+ sumN c) ∣ det A
row-column-power {n} p A r c h = valuation-bound p A (λ i j → r i ℕ.+ c j) (sumN r ℕ.+ sumN c) h bound
  where
  bound : ∀ σ → Increasing 0 (sort σ) → sumN r ℕ.+ sumN c ≤ sumN (λ i → r i ℕ.+ c (lookup σ i))
  bound σ inc = NP.≤-reflexive (sym (trans (sumN-+ r (λ i → c (lookup σ i)))
    (cong (λ z → sumN r ℕ.+ z) (trans (sym (vsum-lookup c σ)) (perm-vsum c σ inc)))))

-- Example: A = [[2,4],[3,2]], p = 2, row weights (1,0), column weights (0,1): 2^2 ∣ det A = −8.
module Example where
  open import Data.Fin.Base using (zero; suc)
  open import Data.Integer.Base using (+_; -[1+_])

  A : Matrix 2 2
  A zero zero = + 2
  A zero (suc zero) = + 4
  A (suc zero) zero = + 3
  A (suc zero) (suc zero) = + 2

  r c : Fin 2 → ℕ
  r zero = 1
  r (suc zero) = 0
  c zero = 0
  c (suc zero) = 1

  entries : ∀ i j → A i j ≡ + 0 ⊎ pw 2 (r i ℕ.+ c j) ∣ A i j
  entries zero zero = inj₂ (divides (+ 1) refl)
  entries zero (suc zero) = inj₂ (divides (+ 1) refl)
  entries (suc zero) zero = inj₂ (divides (+ 3) refl)
  entries (suc zero) (suc zero) = inj₂ (divides (+ 1) refl)

  bound : pw 2 (sumN r ℕ.+ sumN c) ∣ det A
  bound = row-column-power 2 A r c entries

  det-A : det A ≡ -[1+ 7 ]
  det-A = refl
