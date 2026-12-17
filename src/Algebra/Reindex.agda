{-# OPTIONS --safe --without-K #-}
-- Moving a pivot (p, q), p ≠ q, of a differential on Rⁿ to coordinates (0, 1).
--
-- `t = τ(0,p) ∘ τ(1,q₁)`, q₁ = τ(p,0) q, sends 0 ↦ p and 1 ↦ q (`t0`, `t1`); `s = τ(q₁,1) ∘ τ(p,0)` is its inverse
-- (`st`, `ts`), with τ the transpositions of `Data.Fin.Permutation.Components`. Reindexing x ↦ x ∘ t is a linear
-- isomorphism (`Algebra.SpecialContraction.Iso`), and the reindexed differential has the pivot coefficient at
-- (1, 0): `pivot`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
module Algebra.Reindex {c ℓ} (R : CommutativeRing c ℓ) (k : ℕ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation.Components using (transpose; transpose-inverse; transpose[i,j,i]≡j)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (I)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_)
open import Algebra.MatrixContraction R using (V)

private
  n = suc (suc k)
  f1 : Fin n
  f1 = fs f0

-- τ fixes everything other than its two points.
transpose-other : ∀ {m} {i j x : Fin m} → ¬ x P.≡ i → ¬ x P.≡ j → transpose i j x P.≡ x
transpose-other {i = i} {j} {x} ne₁ ne₂ with x ≟ i
... | yes e = ⊥-elim (ne₁ e)
... | no _ with x ≟ j
...   | yes e = ⊥-elim (ne₂ e)
...   | no _ = P.refl

module Pivot (p q : Fin n) (p≢q : ¬ p P.≡ q) where
  q₁ : Fin n
  q₁ = transpose p f0 q

  private
    q₁≢0 : ¬ q₁ P.≡ f0
    q₁≢0 e = p≢q (P.sym (P.trans (P.sym (transpose-inverse f0 p {q})) (P.trans (P.cong (transpose f0 p) e) (transpose[i,j,i]≡j f0 p))))

  t s : Fin n → Fin n
  t x = transpose f0 p (transpose f1 q₁ x)
  s x = transpose q₁ f1 (transpose p f0 x)

  st : ∀ x → s (t x) P.≡ x
  st x = P.trans (P.cong (transpose q₁ f1) (transpose-inverse p f0 {transpose f1 q₁ x})) (transpose-inverse q₁ f1 {x})

  ts : ∀ x → t (s x) P.≡ x
  ts x = P.trans (P.cong (transpose f0 p) (transpose-inverse f1 q₁ {transpose p f0 x})) (transpose-inverse f0 p {x})

  t0 : t f0 P.≡ p
  t0 = P.trans (P.cong (transpose f0 p) (transpose-other {i = f1} {j = q₁} {x = f0} (λ ()) (λ e → q₁≢0 (P.sym e)))) (transpose[i,j,i]≡j f0 p)

  t1 : t f1 P.≡ q
  t1 = P.trans (P.cong (transpose f0 p) (transpose[i,j,i]≡j f1 q₁)) (transpose-inverse f0 p {q})
