{-# OPTIONS --safe --without-K #-}
-- Recovery of elementary symmetric functions from power sums (Newton–Girard, NW-2).
--
-- Over a commutative ring in which multiplication by k ≥ 1 is injective (`Torsionfree`;
-- e.g. any ℚ-algebra, or ℤ), the first n+1 power sums determine the first n+1 elementary
-- symmetric functions:
--
--   p_i(xs) ≈ p_i(ys) for 1 ≤ i ≤ n+1   ⇒   e_k(xs) ≈ e_k(ys) for 0 ≤ k ≤ n+1    (`recover`).
--
-- Proof: strong induction on k with  k e_k = Σ_{a+i=k−1} e_a (−1)ⁱ p_{i+1}  (`Algebra.NewtonGirard.newton`)
-- and cancellation of k.  For lists of length r this recovers the monic polynomial ∏(t − xᵢ)
-- from p₁,…,p_r (coefficients (−1)ᵏ e_k).
-- The converse direction (power sums from elementary functions) needs no division.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.NewtonRecovery {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR renaming (Carrier to R)
open import Algebra.NewtonGirard CR
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; m≤n⇒m<n∨m≡n; <⇒≤pred)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as P
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid

-- Multiplication by k+1 is injective.
Torsionfree : Set (c ⊔ ℓ)
Torsionfree = ∀ k {a b} → n# (suc k) * a ≈ n# (suc k) * b → a ≈ b

-- Sequences agreeing up to index n.
UpTo : ℕ → Seq → Seq → Set ℓ
UpTo n f g = ∀ a → a ≤ n → f a ≈ g a

weaken : ∀ {n f g} → UpTo (suc n) f g → UpTo n f g
weaken h a a≤n = h a (≤-trans a≤n (n≤1+n _))

conv-cong : ∀ {f f′ g g′} n → UpTo n f f′ → UpTo n g g′ → conv f g n ≈ conv f′ g′ n
conv-cong zero hf hg = *-cong (hf 0 z≤n) (hg 0 z≤n)
conv-cong (suc n) hf hg = +-cong (*-cong (hf 0 z≤n) (hg (suc n) ≤-refl))
  (conv-cong n (λ a a≤n → hf (suc a) (s≤s a≤n)) (weaken hg))

e-zero : ∀ xs → e xs 0 ≈ 1#
e-zero [] = refl
e-zero (x ∷ xs) = trans (+-cong (e-zero xs) (zeroʳ x)) (+-identityʳ 1#)

-- Power sums p₁,…,p_m determine e₀,…,e_m.
recover : Torsionfree → ∀ {xs ys} m → (∀ i → i < m → p xs (suc i) ≈ p ys (suc i)) → UpTo m (e xs) (e ys)
recover tf {xs} {ys} zero hp a a≤0 with a≤0
... | z≤n = trans (e-zero xs) (sym (e-zero ys))
recover tf {xs} {ys} (suc n) hp a a≤ with m≤n⇒m<n∨m≡n a≤
... | inj₁ a<suc = ih a (<⇒≤pred a<suc)
  where ih = recover tf {xs} {ys} n (λ i i<n → hp i (≤-trans i<n (n≤1+n _)))
... | inj₂ P.refl = tf n (begin
  n# (suc n) * e xs (suc n)  ≈⟨ newton xs n ⟩
  conv (e xs) (Q xs) n        ≈⟨ conv-cong n ih (λ i i≤n → trans (Q-signed xs i) (trans (*-congˡ (hp i (s≤s i≤n))) (sym (Q-signed ys i)))) ⟩
  conv (e ys) (Q ys) n        ≈⟨ sym (newton ys n) ⟩
  n# (suc n) * e ys (suc n)   ∎)
  where ih = recover tf {xs} {ys} n (λ i i<n → hp i (≤-trans i<n (n≤1+n _)))
