{-# OPTIONS --safe --without-K #-}
-- Saturation defects of diagonal integral maps (finite model of the local reduction defect over a DVR, e.g. ℤ at a prime p).
-- For u = diag(π^{a_0},…,π^{a_{n-1}}) the quotient Q = Λ(uS)/uΛ(S) has Smith exponents a_i and
--     length Q = Σ a_i,   dim Q/πQ = #{i : a_i ≥ 1},   length Q/π^k Q = Σ min(k, a_i).
-- These three numbers are the definitions used here; identifying them with the module-theoretic quantities is the cited
-- classical result (Ulam/shtuka notes §6, Smith normal form), not proved in this file.
-- Composition of diagonal maps adds exponents.  Proved: length is additive; residue and truncated defects are subadditive,
-- and  truncated k ≤ k · residue,  truncated k ≤ length.
module Arithmetic.SaturationDefect where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _⊓_; z≤n; s≤s)
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Data.Sum.Base using (inj₁; inj₂)

ssum : ℕ → (ℕ → ℕ) → ℕ
ssum zero f = 0
ssum (suc n) f = f n + ssum n f

open import Data.Nat.Tactic.RingSolver using (solve-∀)

+-+-shuffle : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
+-+-shuffle = solve-∀

ssum-+ : ∀ n f g → ssum n (λ i → f i + g i) ≡ ssum n f + ssum n g
ssum-+ zero f g = refl
ssum-+ (suc n) f g = trans (cong (f n + g n +_) (ssum-+ n f g)) (+-+-shuffle (f n) (g n) (ssum n f) (ssum n g))

ssum-mono : ∀ n {f g} → (∀ i → f i ≤ g i) → ssum n f ≤ ssum n g
ssum-mono zero h = z≤n
ssum-mono (suc n) h = +-mono-≤ (h n) (ssum-mono n h)

ssum-+-≤ : ∀ n f g h → (∀ i → h i ≤ f i + g i) → ssum n h ≤ ssum n f + ssum n g
ssum-+-≤ n f g h le = ≤-trans (ssum-mono n le) (≤-reflexive (ssum-+ n f g))

-- The three defects of the diagonal map with exponents a.
length-defect : ℕ → (ℕ → ℕ) → ℕ
length-defect = ssum

residue : ℕ → ℕ
residue zero = 0
residue (suc _) = 1

residue-defect : ℕ → (ℕ → ℕ) → ℕ
residue-defect n a = ssum n (λ i → residue (a i))

truncated-defect : ℕ → ℕ → (ℕ → ℕ) → ℕ
truncated-defect k n a = ssum n (λ i → k ⊓ a i)

-- Composition adds exponents.
length-additive : ∀ n a b → length-defect n (λ i → a i + b i) ≡ length-defect n a + length-defect n b
length-additive = ssum-+

residue-subadditive : ∀ n a b → residue-defect n (λ i → a i + b i) ≤ residue-defect n a + residue-defect n b
residue-subadditive n a b = ssum-+-≤ n (λ i → residue (a i)) (λ i → residue (b i)) _ (λ i → r (a i) (b i))
  where
  r : ∀ x y → residue (x + y) ≤ residue x + residue y
  r zero y = ≤-refl′ y
    where ≤-refl′ : ∀ y → residue (zero + y) ≤ residue zero + residue y
          ≤-refl′ zero = z≤n
          ≤-refl′ (suc y) = s≤s z≤n
  r (suc x) y = s≤s z≤n

min-subadditive : ∀ k x y → k ⊓ (x + y) ≤ (k ⊓ x) + (k ⊓ y)
min-subadditive k x y with ≤-total k x | ≤-total k y
... | inj₁ kx | _ = ≤-trans (m⊓n≤m k (x + y)) (≤-trans (≤-reflexive (sym (m≤n⇒m⊓n≡m kx))) (m≤m+n (k ⊓ x) (k ⊓ y)))
... | inj₂ xk | inj₁ ky = ≤-trans (m⊓n≤m k (x + y)) (≤-trans (≤-reflexive (sym (m≤n⇒m⊓n≡m ky))) (m≤n+m (k ⊓ y) (k ⊓ x)))
... | inj₂ xk | inj₂ yk = ≤-trans (m⊓n≤n k (x + y)) (+-mono-≤ (≤-reflexive (sym (m≥n⇒m⊓n≡n xk))) (≤-reflexive (sym (m≥n⇒m⊓n≡n yk))))

truncated-subadditive : ∀ k n a b → truncated-defect k n (λ i → a i + b i) ≤ truncated-defect k n a + truncated-defect k n b
truncated-subadditive k n a b = ssum-+-≤ n _ _ _ (λ i → min-subadditive k (a i) (b i))

truncated≤length : ∀ k n a → truncated-defect k n a ≤ length-defect n a
truncated≤length k n a = ssum-mono n (λ i → m⊓n≤n k (a i))

truncated≤k*residue : ∀ k n a → truncated-defect k n a ≤ k * residue-defect n a
truncated≤k*residue k zero a = z≤n
truncated≤k*residue k (suc n) a = ≤-trans (+-mono-≤ (term (a n)) (truncated≤k*residue k n a)) (≤-reflexive (sym (*-distribˡ-+ k (residue (a n)) (residue-defect n a))))
  where
  term : ∀ x → k ⊓ x ≤ k * residue x
  term zero = ≤-trans (m⊓n≤n k 0) z≤n
  term (suc x) = ≤-trans (m⊓n≤m k (suc x)) (≤-reflexive (sym (*-identityʳ k)))
