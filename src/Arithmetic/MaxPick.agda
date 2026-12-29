{-# OPTIONS --safe --without-K #-}
-- A maximiser among the selected indices of a finite family of rationals.
--
-- For a : Fin k → Bool and f : Fin k → ℚ either some j with a j = true satisfies
-- f l ≤ f j for every selected l, or no index is selected.  Recursion on k.
module Arithmetic.MaxPick where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; _≤_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-total)
open import Relation.Binary.PropositionalEquality using (_≡_; refl) renaming (trans to ≡-trans; sym to ≡-sym)

private
  tf : true ≡ false → ∀ {A : Set} → A
  tf ()

pick : ∀ k (a : Fin k → Bool) (f : Fin k → ℚ)
     → Σ (Fin k) (λ j → a j ≡ true × (∀ l → a l ≡ true → f l ≤ f j)) ⊎ (∀ l → a l ≡ false)
pick ℕ.zero a f = inj₂ (λ ())
pick (ℕ.suc k) a f with pick k (λ l → a (suc l)) (λ l → f (suc l))
... | inj₂ none with a zero in e0
...   | true = inj₁ (zero , e0 , λ { zero _ → ≤-refl ; (suc l) al → tf (≡-trans (≡-sym al) (none l)) })
...   | false = inj₂ (λ { zero → e0 ; (suc l) → none l })
pick (ℕ.suc k) a f | inj₁ (j , aj , w) with a zero in e0
...   | false = inj₁ (suc j , aj , λ { zero az → tf (≡-trans (≡-sym az) e0) ; (suc l) al → w l al })
...   | true with ≤-total (f zero) (f (suc j))
...     | inj₁ le = inj₁ (suc j , aj , λ { zero _ → le ; (suc l) al → w l al })
...     | inj₂ le = inj₁ (zero , e0 , λ { zero _ → ≤-refl ; (suc l) al → ≤-trans (w l al) le })
