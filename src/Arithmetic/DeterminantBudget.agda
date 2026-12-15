{-# OPTIONS --safe --without-K #-}
-- Determinant budget of an integer matrix from residue-locus bounds.
--
-- Let A be an n × n integer matrix with Smith diagonal (dᵢ), b ≥ 2, and aᵢ ≤ N exponents with
-- b^aᵢ ∣ dᵢ. Suppose for each j < N that the locus {w | A w ≡ 0 mod b^(j+1)} contains no family of
-- more than δⱼ vectors that is independent modulo b (`Arithmetic.SmithResidue.Bound`). Then
--     Σᵢ aᵢ ≤ Σ_{j<N} δⱼ.
-- With aᵢ = the b-adic exponent of dᵢ, the left side is the exponent of b in ∏ dᵢ = ±det A.
-- Proof: Σᵢ aᵢ = Σ_{j<N} #{i | j < aᵢ} (`Arithmetic.TailCount`), and j < aᵢ gives b^(j+1) ∣ b^aᵢ ∣ dᵢ,
-- so the j-th tail is at most #{i | b^(j+1) ∣ dᵢ} ≤ δⱼ (`Arithmetic.SmithResidue.tail-bound`).
-- Not proved here: det A = ± ∏ dᵢ, and the identification of aᵢ with the exact valuation.
module Arithmetic.DeterminantBudget where

import Algebra.Bundles
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as NDiv
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-trans; ∣ᵤ⇒∣)
open import Relation.Nullary using (Dec; yes; no; does)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Divisibility.Signed using (_∣?_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Integer.Properties as ZP
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Finite.Enum
import Finite.Partition as FP
open import Arithmetic.Profile using (ind)
open import Arithmetic.Hall using (ind-yes; ind-no)
open import Arithmetic.TailCount using (sumRange; sumRange-mono; ind-range)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.SmithResidue using (Bound; tail-bound; d; S; count)

sumN : ∀ {n} → (Fin n → ℕ) → ℕ
sumN = sum

sumN-+ : ∀ {n} (f g : Fin n → ℕ) → sumN (λ i → f i + g i) ≡ sumN f + sumN g
sumN-+ {zero} f g = refl
sumN-+ {suc n} f g = trans (cong (λ z → f fz + g fz + z) (sumN-+ (λ i → f (fs i)) (λ i → g (fs i)))) (rearr (f fz) (g fz) (sumN (λ i → f (fs i))) (sumN (λ i → g (fs i))))
  where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver
  rearr : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
  rearr = solve 4 (λ p q r s → (p :+ q) :+ (r :+ s) := (p :+ r) :+ (q :+ s)) refl

-- Exchange Σ_{j<N} and Σᵢ.
swapF : ∀ {n} N (g : ℕ → Fin n → ℕ) → sumRange N (λ j → sumN (g j)) ≡ sumN (λ i → sumRange N (λ j → g j i))
swapF {n} zero g = sym (sum-zeros n)
  where sum-zeros : ∀ n → sumN {n} (λ _ → 0) ≡ 0
        sum-zeros zero = refl
        sum-zeros (suc n) = sum-zeros n
swapF (suc N) g = trans (cong (λ z → z + sumN (g N)) (swapF N g)) (sym (sumN-+ (λ i → sumRange N (λ j → g j i)) (g N)))

-- The size of an enumeration is the number of members.
step-n : ∀ {m} (S : Fin (ℕ.suc m) → Bool) (E′ : Enumeration (λ y → S (fs y))) b (eq : S fz ≡ b) →
  Enumeration.n (step S E′ b eq) ≡ FP.ind b + Enumeration.n E′
step-n S E′ true eq = refl
step-n S E′ false eq = refl

enum-count : ∀ {m} (S : Fin m → Bool) → sumN (λ i → FP.ind (S i)) ≡ Enumeration.n (enum S)
enum-count {zero} S = refl
enum-count {suc m} S = trans (cong (λ z → FP.ind (S fz) + z) (enum-count (λ y → S (fs y))))
                             (sym (step-n S (enum (λ y → S (fs y))) (S fz) refl))

------------------------------------------------------------------------
-- The budget

yes-true : ∀ {P : Set} (x : Dec P) → P → does x ≡ true
yes-true (yes _) _ = refl
yes-true (no ¬p) p = ⊥-elim (¬p p)

module _ {n} (A : Matrix n n) (b : ℕ) (a : Fin n → ℕ) (N : ℕ) (δ : ℕ → ℕ)
         (div : ∀ i → pw b (a i) ∣ d A (ℤ.+ b) (ℤ.+ b) i)
         (aN : ∀ i → a i ≤ N)
         (bound : ∀ j → j < N → Bound A (ℤ.+ b) (pw b (suc j)) (δ j)) where

  -- If j < aᵢ then b^(j+1) ∣ dᵢ.
  member : ∀ j i → j < a i → pw b (suc j) ∣ d A (ℤ.+ b) (ℤ.+ b) i
  member j i lt = ∣-trans (∣ᵤ⇒∣ (NDiv.n≤o⇒m^n∣m^o b lt)) (div i)

  -- The j-th tail is at most the number of Smith entries divisible by b^(j+1).
  tail≤count : ∀ j → sumN (λ i → ind j (a i)) ≤ sumN (λ i → FP.ind (S A (ℤ.+ b) (pw b (suc j)) i))
  tail≤count j = sum-mono (λ i → pointwise i)
    where
    sum-mono : ∀ {m} {f g : Fin m → ℕ} → (∀ i → f i ≤ g i) → sumN f ≤ sumN g
    sum-mono {zero} h = z≤n
    sum-mono {suc m} h = NP.+-mono-≤ (h fz) (sum-mono (λ i → h (fs i)))
    pointwise : ∀ i → ind j (a i) ≤ FP.ind (S A (ℤ.+ b) (pw b (suc j)) i)
    pointwise i with NP.≤-<-connex (a i) j
    ... | inj₁ le = E.subst (_≤ _) (sym (ind-no j (a i) (λ lt → NP.<⇒≱ lt le))) z≤n
    ... | inj₂ lt = E.subst₂ _≤_ (sym (ind-yes j (a i) lt)) (sym (hit i lt)) (s≤s z≤n)
      where
      hit : ∀ i → j < a i → FP.ind (S A (ℤ.+ b) (pw b (suc j)) i) ≡ 1
      hit i lt = cong FP.ind (dec⇐ (ℤ.+ b) i lt)
        where dec⇐ : ∀ q i → j < a i → S A (ℤ.+ b) (pw b (suc j)) i ≡ true
              dec⇐ q i lt = yes-true (pw b (suc j) ∣? d A (ℤ.+ b) (ℤ.+ b) i) (member j i lt)

  budget : sumN a ≤ sumRange N δ
  budget = NP.≤-trans (NP.≤-reflexive (trans (sum-cong-≋ {n} (λ i → sym (ind-range N (a i) (aN i)))) (sym (swapF N (λ j i → ind j (a i))))))
             (sumRange-mono N (λ j lt → NP.≤-trans (tail≤count j) (NP.≤-trans (NP.≤-reflexive (enum-count (S A (ℤ.+ b) (pw b (suc j))))) (tail-bound A (ℤ.+ b) (pw b (suc j)) (bound j lt)))))
