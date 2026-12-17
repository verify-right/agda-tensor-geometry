{-# OPTIONS --safe --without-K #-}
-- A sum of nonnegative integers over an injective selection is at most the full sum:
-- for injective j : Fin r → Fin n and w ≥ 0, ∑ₐ w (j a) ≤ ∑_c w c.
-- Proof: split off w (j 0) with `sum-remove`, shift the remaining selection by `punchOut`
-- (still injective) and recurse; the r = 0 case is nonnegativity of the full sum.
module Algebra.SelectedSum where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _≤_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin; zero; suc; punchIn; punchOut)
open import Data.Fin.Properties using (punchIn-punchOut; punchOut-injective; suc-injective)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Properties.CommutativeMonoid.Sum Z.+-0-commutativeMonoid using (sum; sum-remove; sum-cong-≗)

Injective : ∀ {r n} → (Fin r → Fin n) → Set
Injective j = ∀ {a b} → j a ≡ j b → a ≡ b

sum-nonneg : ∀ {n} (w : Fin n → ℤ) → (∀ c → + 0 ≤ w c) → + 0 ≤ sum w
sum-nonneg {zero} w nn = Z.≤-refl
sum-nonneg {suc n} w nn = Z.+-mono-≤ (nn zero) (sum-nonneg (w ∘ suc) (nn ∘ suc))

selected-sum : ∀ {r n} (j : Fin r → Fin n) → Injective j → (w : Fin n → ℤ) → (∀ c → + 0 ≤ w c) →
  sum (w ∘ j) ≤ sum w
selected-sum {zero} j inj w nn = sum-nonneg w nn
selected-sum {suc r} {zero} j inj w nn with j zero
... | ()
selected-sum {suc r} {suc n} j inj w nn =
  subst (w (j zero) + sum (w ∘ j ∘ suc) ≤_) (sym (sum-remove {i = j zero} w))
    (Z.+-mono-≤ (Z.≤-refl {w (j zero)}) (subst (_≤ sum (w ∘ punchIn (j zero))) (sum-cong-≗ back)
      (selected-sum j′ inj′ (w ∘ punchIn (j zero)) (nn ∘ punchIn (j zero)))))
  where
  apart : ∀ a → j zero ≢ j (suc a)
  apart a e with inj e
  ... | ()
  j′ : Fin r → Fin n
  j′ a = punchOut (apart a)
  back : ∀ a → w (punchIn (j zero) (j′ a)) ≡ w (j (suc a))
  back a = cong w (punchIn-punchOut (apart a))
  inj′ : Injective j′
  inj′ {a} {b} e = suc-injective (inj (punchOut-injective (apart a) (apart b) e))
