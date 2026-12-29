{-# OPTIONS --safe --without-K #-}
-- Equality cases for sums of squares of nonzero integers.
--   * x · x ≡ 1 forces x ≡ ±1                                      (`square-one`);
--   * a sum of n integers, each ≥ 1, equal to n has every term 1   (`sum-all-one`).
-- These are the two arithmetic steps behind the equality case of the covolume floor of
-- `Arithmetic.RootLatticeFloor`: when det (W Wᵀ) = c+1, every one of the c+1 selected minors equals ±1.
module Arithmetic.UnitSumRigidity where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties as N using ()
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum)

-- Natural-number core: n * n ≡ 1 forces n ≡ 1 (and n = 0 is excluded).
nat-square-one : ∀ n → n ℕ.* n ≡ 1 → n ≡ 1
nat-square-one zero ()
nat-square-one (suc zero) _ = refl
nat-square-one (suc (suc n)) ()

square-one : ∀ x → x ℤ.* x ≡ + 1 → x ≡ + 1 ⊎ x ≡ -[1+ 0 ]
square-one x e = go x (nat-square-one ℤ.∣ x ∣ (trans (sym (Z.abs-* x x)) (cong ℤ.∣_∣ e)))
  where
  go : ∀ x → ℤ.∣ x ∣ ≡ 1 → x ≡ + 1 ⊎ x ≡ -[1+ 0 ]
  go (+ .1) refl = inj₁ refl
  go -[1+ .0 ] refl = inj₂ refl

-- A sum of n terms, each ≥ 1, is ≥ n.
sum-lower : ∀ {n} (f : Fin n → ℤ) → (∀ i → + 1 ℤ.≤ f i) → + n ℤ.≤ sum f
sum-lower {zero} f h = ℤ.+≤+ ℕ.z≤n
sum-lower {suc n} f h = Z.+-mono-≤ (h zero) (sum-lower (λ i → f (suc i)) (λ i → h (suc i)))

-- a + b = 1 + n, 1 ≤ a, n ≤ b force a = 1 and b = n.
pair-one : ∀ {n} a b → + 1 ℤ.≤ a → + n ℤ.≤ b → a ℤ.+ b ≡ + suc n → a ≡ + 1 × b ≡ + n
pair-one (+ suc m) (+ k) (ℤ.+≤+ _) (ℤ.+≤+ n≤k) e = go m k n≤k (Z.+-injective e)
  where
  go : ∀ m k {n} → n ℕ.≤ k → suc m ℕ.+ k ≡ suc n → (+ suc m ≡ + 1) × (+ k ≡ + n)
  go zero k {n} n≤k eq = refl , cong +_ (N.suc-injective eq)
  go (suc m) k {n} n≤k eq = ⊥-elim (N.<⇒≱ {k} {suc k} N.≤-refl (N.≤-trans (ℕ.s≤s (N.m≤n+m k m)) (subst (ℕ._≤ k) (sym (N.suc-injective eq)) n≤k)))
pair-one (+ 0) _ (ℤ.+≤+ ()) _ _
pair-one -[1+ _ ] _ () _ _
pair-one (+ suc m) -[1+ _ ] _ () _

-- If every term is ≥ 1 and the sum is n, every term is 1.
sum-all-one : ∀ {n} (f : Fin n → ℤ) → (∀ i → + 1 ℤ.≤ f i) → sum f ≡ + n → ∀ i → f i ≡ + 1
sum-all-one {suc n} f h e zero =
  proj₁ (pair-one (f zero) (sum (λ i → f (suc i))) (h zero) (sum-lower (λ i → f (suc i)) (λ i → h (suc i))) e)
sum-all-one {suc n} f h e (suc i) =
  sum-all-one (λ j → f (suc j)) (λ j → h (suc j))
    (proj₂ (pair-one (f zero) (sum (λ i → f (suc i))) (h zero) (sum-lower (λ i → f (suc i)) (λ i → h (suc i))) e)) i
