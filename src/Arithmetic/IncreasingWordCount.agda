{-# OPTIONS --safe --without-K #-}
-- The number of increasing words of length d over Fin n is the binomial coefficient n C d.
--
-- Let T(ℓ, d) be the number of increasing words of length d over Fin n whose letters are all ≥ ℓ
-- (`Increasing ℓ`). A word a ∷ v is counted exactly when ℓ ≤ a and v is counted for ℓ = a + 1, so
--   T(ℓ, d+1) = Σ_{a ≥ ℓ} T(a+1, d),   T(ℓ, d) = (n ∸ ℓ) C d.
-- The sum is a hockey-stick identity, proved by induction on n from Pascal's rule
-- (`Data.Nat.Combinatorics.nCk+nC[k+1]≡[n+1]C[k+1]`).
module Arithmetic.IncreasingWordCount where

open import Data.Bool.Base using (if_then_else_; true; false)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s; pred)
import Data.Nat.Properties as NP
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1])
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary.Decidable using (does; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
import Data.Integer.Properties as Z
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (increasing?)
open import Arithmetic.MinorProductBound using (sumN; boxN; sumN-cong; boxN-cong; boxN-scale; wt; count)

d2n : ∀ {A : Set} → Dec A → ℕ
d2n (yes _) = 1
d2n (no _) = 0

d2n-iff : ∀ {A B : Set} (d : Dec A) (e : Dec B) → (A → B) → (B → A) → d2n d ≡ d2n e
d2n-iff (yes _) (yes _) _ _ = refl
d2n-iff (yes a) (no ¬b) f _ = ⊥-elim (¬b (f a))
d2n-iff (no ¬a) (yes b) _ g = ⊥-elim (¬a (g b))
d2n-iff (no _) (no _) _ _ = refl

-- Indicator of Increasing ℓ.
ind : ∀ {n d} → ℕ → Vec (Fin n) d → ℕ
ind ℓ v = d2n (increasing? ℓ v)

-- Indicator of ℓ ≤ a.
le : ℕ → ℕ → ℕ
le ℓ a = d2n (ℓ NP.≤? a)

ind-cons : ∀ {n d} ℓ (a : Fin n) (v : Vec (Fin n) d) → ind ℓ (a ∷ v) ≡ ind (suc (toℕ a)) v ℕ.* le ℓ (toℕ a)
ind-cons ℓ a v with ℓ NP.≤? toℕ a | increasing? (suc (toℕ a)) v
... | yes p | yes q = refl
... | yes p | no ¬q = refl
... | no ¬p | w = sym (NP.*-zeroʳ (d2n w))

ind0 : ∀ {n d} (v : Vec (Fin n) d) → ind 0 v ≡ wt v
ind0 v with increasing? 0 v
... | yes _ = refl
... | no _ = refl

le0 : ∀ a → le 0 a ≡ 1
le0 a with 0 NP.≤? a
... | yes p = refl
... | no ¬p = ⊥-elim (¬p z≤n)

le-suc : ∀ ℓ b → le ℓ (suc b) ≡ le (pred ℓ) b
le-suc zero b = trans (le0 (suc b)) (sym (le0 b))
le-suc (suc ℓ) b = d2n-iff (suc ℓ NP.≤? suc b) (ℓ NP.≤? b) NP.≤-pred s≤s

le-sz : ∀ ℓ → le (suc ℓ) 0 ≡ 0
le-sz ℓ with suc ℓ NP.≤? 0
... | no _ = refl

C0 : ∀ n → n C 0 ≡ 1
C0 n = refl

-- Hockey stick: Σ_{a ≥ ℓ, a < n} ((n − a − 1) C d) = (n − ℓ) C (d + 1).
hockey : ∀ n ℓ d → sumN {n} (λ a → ((n ∸ suc (toℕ a)) C d) ℕ.* le ℓ (toℕ a)) ≡ (n ∸ ℓ) C suc d
hockey zero ℓ d = sym (cong (_C suc d) (NP.0∸n≡0 ℓ))
hockey (suc n) zero d = trans
  (cong₂ _+_ (trans (cong ((n C d) ℕ.*_) (le0 0)) (NP.*-identityʳ (n C d))) (trans
    (sumN-cong {n = n} {f = λ b → ((suc n ∸ suc (toℕ (suc b))) C d) ℕ.* le 0 (toℕ (suc b))} {g = λ b → ((n ∸ suc (toℕ b)) C d) ℕ.* le 0 (toℕ b)}
      (λ b → cong (((n ∸ suc (toℕ b)) C d) ℕ.*_) (trans (le-suc 0 (toℕ b)) refl)))
    (hockey n zero d)))
  (nCk+nC[k+1]≡[n+1]C[k+1] n d)
hockey (suc n) (suc ℓ) d = trans
  (cong₂ _+_ (trans (cong ((n C d) ℕ.*_) (le-sz ℓ)) (NP.*-zeroʳ (n C d))) (trans
    (sumN-cong {n = n} {f = λ b → ((suc n ∸ suc (toℕ (suc b))) C d) ℕ.* le (suc ℓ) (toℕ (suc b))} {g = λ b → ((n ∸ suc (toℕ b)) C d) ℕ.* le ℓ (toℕ b)}
      (λ b → cong (((n ∸ suc (toℕ b)) C d) ℕ.*_) (le-suc (suc ℓ) (toℕ b)))
    )
    (hockey n ℓ d)))
  refl

-- Number of increasing words of length d with all letters ≥ ℓ.
ind-count : ∀ n ℓ d → boxN {m = n} {d = d} (ind ℓ) ≡ (n ∸ ℓ) C d
ind-count n ℓ zero = refl
ind-count n ℓ (suc d) = trans
  (sumN-cong {n = n} {f = λ a → boxN {m = n} {d = d} (λ v → ind ℓ (a ∷ v))} {g = λ a → ((n ∸ suc (toℕ a)) C d) ℕ.* le ℓ (toℕ a)}
    (step n ℓ d (λ ℓ' → ind-count n ℓ' d)))
  (hockey n ℓ d)
  where
  step : ∀ n ℓ d → (∀ ℓ' → boxN {m = n} {d = d} (ind ℓ') ≡ (n ∸ ℓ') C d) → ∀ a →
    boxN {m = n} {d = d} (λ v → ind ℓ (a ∷ v)) ≡ ((n ∸ suc (toℕ a)) C d) ℕ.* le ℓ (toℕ a)
  step n ℓ d ih a = trans
    (boxN-cong {m = n} {d = d} {F = λ v → ind ℓ (a ∷ v)} {G = λ v → ind (suc (toℕ a)) v ℕ.* le ℓ (toℕ a)} (ind-cons ℓ a))
    (trans (boxN-scale {m = n} {d = d} (ind (suc (toℕ a))) (le ℓ (toℕ a)))
      (cong (ℕ._* le ℓ (toℕ a)) (ih (suc (toℕ a)))))

-- c(n, d) = n C d.
count≡C : ∀ n d → count n d ≡ n C d
count≡C n d = trans (boxN-cong {m = n} {d = d} (λ v → sym (ind0 v))) (trans (ind-count n 0 d) refl)
