{-# OPTIONS --safe --without-K #-}
-- Averaging principle: a weighted average of rationals with nonnegative
-- weights is at least the value at some index, found by a fold.
module Arithmetic.FiniteAverage where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; nonNegative)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve-∀)

wsum : ∀ {n} → Vec ℚ n → ℚ
wsum []       = 0ℚ
wsum (w ∷ ws) = w + wsum ws

-- Σ wᵢvᵢ
wdot : ∀ {n} → Vec ℚ n → Vec ℚ n → ℚ
wdot []       []       = 0ℚ
wdot (w ∷ ws) (v ∷ vs) = w * v + wdot ws vs

Nonneg : ∀ {n} → Vec ℚ n → Set
Nonneg = All (0ℚ ≤_)

wsum-nonneg : ∀ {n} {w : Vec ℚ n} → Nonneg w → 0ℚ ≤ wsum w
wsum-nonneg []         = R.≤-refl
wsum-nonneg {w = w ∷ ws} (p ∷ ps) = R.≤-trans (R.≤-reflexive (sym (R.+-identityʳ 0ℚ))) (R.+-mono-≤ p (wsum-nonneg ps))

private
  mulMono : ∀ {a x y} → 0ℚ ≤ a → x ≤ y → a * x ≤ a * y
  mulMono {a} 0≤a x≤y = R.*-monoˡ-≤-nonNeg a {{nonNegative 0≤a}} x≤y

  d₁ : ∀ w S v → (w + S) * v ≡ w * v + S * v
  d₁ = solve-∀
  d₂ : ∀ w v → (w + 0ℚ) * v ≡ w * v + 0ℚ
  d₂ = solve-∀
  d₃ : ∀ w x → w * x + 0ℚ ≡ w * x
  d₃ = solve-∀

-- Σw · vᵢ ≤ Σ wⱼvⱼ for some i.  Argmin fold over the nonempty vector.
avg-index : ∀ {n} (w v : Vec ℚ (suc n)) → Nonneg w →
            ∃ λ i → wsum w * lookup v i ≤ wdot w v
avg-index (w ∷ []) (v ∷ []) _ = zero , R.≤-reflexive (trans (d₂ w v) refl)
avg-index (w ∷ w′ ∷ ws) (v ∷ v′ ∷ vs) (p ∷ ps) with avg-index (w′ ∷ ws) (v′ ∷ vs) ps
... | j , ih with R.≤-total v (lookup (v′ ∷ vs) j)
...   | inj₁ v≤vj = zero ,
        R.≤-trans (R.≤-reflexive (d₁ w S v))
          (R.+-monoʳ-≤ (w * v) (R.≤-trans (mulMono S≥0 v≤vj) ih))
  where S = wsum (w′ ∷ ws) ; S≥0 = wsum-nonneg ps
...   | inj₂ vj≤v = suc j ,
        R.≤-trans (R.≤-reflexive (d₁ w S vj))
          (R.+-mono-≤ (mulMono p vj≤v) ih)
  where S = wsum (w′ ∷ ws) ; vj = lookup (v′ ∷ vs) j

-- With Σw = 1.
avg-witness : ∀ {n} (w v : Vec ℚ (suc n)) → Nonneg w → wsum w ≡ 1ℚ →
              ∃ λ i → lookup v i ≤ wdot w v
avg-witness w v nn s1 with avg-index w v nn
... | i , h = i , subst (_≤ wdot w v) (trans (cong (_* lookup v i) s1) (R.*-identityˡ _)) h
