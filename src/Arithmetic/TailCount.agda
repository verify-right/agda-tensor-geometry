{-# OPTIONS --safe --without-K #-}
-- Tail counts and the determinant budget.
--
-- For exponents aᵢ ≤ N, the exponent sum is the sum of tail counts:
--     Σᵢ aᵢ = Σ_{j<N} T_a(j),   T_a(j) = #{i | j < aᵢ}.                     (`sum-tails`)
-- If the residue spaces P_j bound the tails, T_a(j) ≤ d_j for j < N, then
--     Σᵢ aᵢ ≤ Σ_{j<N} d_j,                                                   (`budget`)
-- so |det D| = p^(Σ aᵢ) divides p^(Σ_{j<N} d_j). This is the finite shadow of
-- TauCeti `Matrix.det_dvd_pow_sum_finrank_of_residue_bounds` (SmithNormalForm/ResidueBounds.lean),
-- for exponent lists over a discrete valuation; the tails are the complement of the
-- cumulative profile C_a of `Arithmetic.Profile` (T_a(j) = n − C_a(j+1)).
module Arithmetic.TailCount where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; +-mono-≤; <⇒≤; +-comm; +-identityʳ; ≤-<-connex; <⇒≱; n≤1+n)
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.Profile using (ind)
open import Arithmetic.Hall using (ind-yes; ind-no)
open import Finite.SumN public using ()
  renaming (sumN to sumRange; sumN-add to sumRange-+; sumN-mono to sumRange-mono)

sumL : (ℕ → ℕ) → List ℕ → ℕ
sumL f [] = 0
sumL f (x ∷ xs) = f x + sumL f xs

-- #{i | j < aᵢ}
tail : List ℕ → ℕ → ℕ
tail a j = sumL (λ x → ind j x) a

-- Σ_{j<N} [j < a] = N when N ≤ a.
ind-range-gt : ∀ N a → N ≤ a → sumRange N (λ j → ind j a) ≡ N
ind-range-gt zero a le = refl
ind-range-gt (suc N) a le = trans (cong₂ _+_ (ind-range-gt N a (<⇒≤ le)) (ind-yes N a le)) (+-comm N 1)

-- Σ_{j<N} [j < a] = a when a ≤ N.
ind-range : ∀ N a → a ≤ N → sumRange N (λ j → ind j a) ≡ a
ind-range zero zero le = refl
ind-range (suc N) a le with ≤-<-connex a N
... | inj₁ le′ = trans (cong₂ _+_ (ind-range N a le′) (ind-no N a (λ lt → <⇒≱ lt le′))) (+-identityʳ a)
... | inj₂ lt = trans (cong₂ _+_ (ind-range-gt N a (<⇒≤ lt)) (ind-yes N a lt)) (trans (+-comm N 1) (sym (≤-antisym le lt)))

swap : ∀ N (g : ℕ → ℕ → ℕ) a → sumRange N (λ j → sumL (λ x → g j x) a) ≡ sumL (λ x → sumRange N (λ j → g j x)) a
swap N g [] = zeros N
  where zeros : ∀ N → sumRange N (λ j → 0) ≡ 0
        zeros zero = refl
        zeros (suc N) = trans (cong (_+ 0) (zeros N)) refl
swap N g (x ∷ a) = trans (sumRange-+ N (λ j → g j x) (λ j → sumL (λ y → g j y) a)) (cong (sumRange N (λ j → g j x) +_) (swap N g a))

-- All exponents ≤ N.
data Bounded (N : ℕ) : List ℕ → Set where
  []  : Bounded N []
  _∷_ : ∀ {x xs} → x ≤ N → Bounded N xs → Bounded N (x ∷ xs)

-- The exponent sum is the sum of the tail counts.
sum-tails : ∀ {N a} → Bounded N a → sumL (λ x → x) a ≡ sumRange N (tail a)
sum-tails {N} {a} b = sym (trans (swap N (λ j x → ind j x) a) (sumL-cong b))
  where
  sumL-cong : ∀ {as} → Bounded N as → sumL (λ x → sumRange N (λ j → ind j x)) as ≡ sumL (λ x → x) as
  sumL-cong [] = refl
  sumL-cong (le ∷ r) = cong₂ _+_ (ind-range N _ le) (sumL-cong r)

-- Determinant budget: tails bounded by residue-space dimensions d_j bound the exponent sum.
budget : ∀ {N a} (d : ℕ → ℕ) → Bounded N a → (∀ j → j < N → tail a j ≤ d j) → sumL (λ x → x) a ≤ sumRange N d
budget d b h = ≤-trans (≤-reflexive (sum-tails b)) (sumRange-mono _ h)

-- Example: diag(1, p, p²) with N = 2: tails T(0) = 2, T(1) = 1, exponent sum 3.
private
  example : tail (0 ∷ 1 ∷ 2 ∷ []) 0 ≡ 2 × tail (0 ∷ 1 ∷ 2 ∷ []) 1 ≡ 1 × sumL (λ x → x) (0 ∷ 1 ∷ 2 ∷ []) ≡ 3
  example = refl , refl , refl
    where open import Data.Product.Base using (_,_)
