{-# OPTIONS --safe --without-K #-}
-- Elimination for the concatenated family `Stuhler.Inequality.ext`.
--
-- For a : Fin p → ℚⁿ and c : Fin m → ℚⁿ, the family `ext a c` lists a and then c. Write L and R for the
-- embeddings of the two index sets into Fin (m + p). A property Q of indexed vectors that holds for
-- (L i, aᵢ) and for (R j, cⱼ) holds for (i, (ext a c)ᵢ) for every i                    (`ext-elim`).
-- No function extensionality is needed, since Q may be a coordinatewise statement.
module Stuhler.ExtIndex {n} where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; inject₁; fromℕ; toℕ; cast; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Data.Rational.Properties as QP
open import Lattice.GramSchmidt QP.+-*-commutativeRing using (snoc; snoc-old; snoc-new; View; view; old; new)
open import Stuhler.Shrink {n} using (V)
open import Stuhler.Inequality {n} using (ext)

L : ∀ {p} m → Fin p → Fin (m + p)
L {p} m i = cast (NP.+-comm p m) (i ↑ˡ m)

R : ∀ {p} m → Fin m → Fin (m + p)
R {p} m j = cast (NP.+-comm p m) (p ↑ʳ j)

toℕ-L : ∀ {p} m (i : Fin p) → toℕ (L m i) ≡ toℕ i
toℕ-L m i = trans (FP.toℕ-cast _ (i ↑ˡ m)) (FP.toℕ-↑ˡ i m)

toℕ-R : ∀ {p} m (j : Fin m) → toℕ (R {p} m j) ≡ p + toℕ j
toℕ-R {p} m j = trans (FP.toℕ-cast _ (p ↑ʳ j)) (FP.toℕ-↑ʳ p j)

private
  L-suc : ∀ {p} m (i : Fin p) → L (suc m) i ≡ inject₁ (L m i)
  L-suc m i = FP.toℕ-injective (trans (toℕ-L (suc m) i) (sym (trans (FP.toℕ-inject₁ (L m i)) (toℕ-L m i))))

  R-old : ∀ {p} m (j : Fin m) → R {p} (suc m) (inject₁ j) ≡ inject₁ (R m j)
  R-old {p} m j = FP.toℕ-injective (trans (toℕ-R {p} (suc m) (inject₁ j))
    (trans (cong (p +_) (FP.toℕ-inject₁ j)) (sym (trans (FP.toℕ-inject₁ (R {p} m j)) (toℕ-R m j)))))

  R-new : ∀ {p} m → R {p} (suc m) (fromℕ m) ≡ fromℕ (m + p)
  R-new {p} m = FP.toℕ-injective (trans (toℕ-R {p} (suc m) (fromℕ m))
    (trans (cong (p +_) (FP.toℕ-fromℕ m)) (trans (NP.+-comm p m) (sym (FP.toℕ-fromℕ (m + p))))))

ext-elim : ∀ {ℓ p} m {a : Fin p → V} {c : Fin m → V} (Q : Fin (m + p) → V → Set ℓ) →
  (∀ i → Q (L m i) (a i)) → (∀ j → Q (R m j) (c j)) → ∀ i → Q i (ext a c i)
ext-elim zero {a} Q left right i =
  subst (λ k → Q k (a i)) (FP.toℕ-injective (toℕ-L 0 i)) (left i)
ext-elim {p = p} (suc m) {a} {c} Q left right i = go (view i)
  where
  init : Fin (m + p) → V
  init = ext a (λ j → c (inject₁ j))
  last : V
  last = c (fromℕ m)
  go : ∀ {i} → View (m + p) i → Q i (snoc init last i)
  go (old i) = subst (Q (inject₁ i)) (sym (snoc-old init last i))
    (ext-elim m (λ k → Q (inject₁ k))
      (λ k → subst (λ t → Q t (a k)) (L-suc m k) (left k))
      (λ j → subst (λ t → Q t (c (inject₁ j))) (R-old m j) (right (inject₁ j))) i)
  go new = subst (Q (fromℕ (m + p))) (sym (snoc-new init last))
    (subst (λ t → Q t last) (R-new m) (right (fromℕ m)))
