{-# OPTIONS --safe --without-K #-}
-- Gathering labels into contiguous intervals (piece (a) of the block-sparse minor lemma).
--
-- Let J : Fin k → ℕ be a label function (for example the index of a label class, read as a number).
-- Selection sort gives an injective σ : Fin k → Fin k whose labels are nondecreasing along positions:
--     p ≤ q  ⇒  J (σ p) ≤ J (σ q).                                  (`sorted`)
-- Consequently every label class {x | J x = c} occupies an interval of positions in σ.
-- Proof, by induction on k. Choose m with J m minimal (`minimal`). Put m in front, and sort the remaining
-- k − 1 indices by the induction hypothesis: the rest is embedded by `punchIn m`, which avoids m.
--
-- Only injectivity of σ is needed downstream: `Matrix.DeterminantReindex.det-reindex` gives
-- |det (M ∘ (σ × σ))| = |det M| with no sign of σ, since Pσ · Qσ = I for injective σ.
-- No surjectivity, inverse or permutation-sign argument is used.
module Arithmetic.LabelSort where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-total)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Fin.Properties using (punchIn-injective; punchInᵢ≢i)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong)
open import Data.Empty using (⊥-elim)

-- Injectivity of a function between finite types.
Inj : ∀ {A B : Set} → (A → B) → Set
Inj {A} f = ∀ {i j} → f i ≡ f j → i ≡ j
-- A map is nondecreasing: labels along positions.
Mono : ∀ {k} → (Fin k → Fin k) → (Fin k → ℕ) → Set
Mono {k} σ J = ∀ {p q : Fin k} → toℕ p ≤ toℕ q → J (σ p) ≤ J (σ q)

------------------------------------------------------------------------
-- A minimal label.

minimal : ∀ n (J : Fin (suc n) → ℕ) → ∃ (λ m → ∀ x → J m ≤ J x)
minimal zero J = F.zero , λ { F.zero → ≤-refl }
minimal (suc n) J with minimal n (J ∘ F.suc)
... | m , m-min with ≤-total (J F.zero) (J (F.suc m))
... | inj₁ j0≤jm = F.zero , λ { F.zero → ≤-refl ; (F.suc x) → ≤-trans j0≤jm (m-min x) }
... | inj₂ jm≤j0 = F.suc m , λ { F.zero → jm≤j0 ; (F.suc x) → m-min x }

------------------------------------------------------------------------
-- Sorting by induction on k.

sorted : ∀ k (J : Fin k → ℕ) → ∃ (λ σ → Inj σ × Mono σ J)
sorted zero J = base-id , base-inj , base-mono
  where
  base-id : Fin zero → Fin zero
  base-id i = i
  base-inj : Inj base-id
  base-inj {()}
  base-mono : Mono base-id J
  base-mono {()}
sorted (suc n) J with minimal n J
... | m , m-min with sorted n (J ∘ F.punchIn m)
... | τ , τ-inj , τ-mono = σ , σ-inj , σ-mono
  where
  σ : Fin (suc n) → Fin (suc n)
  σ F.zero = m
  σ (F.suc p) = F.punchIn m (τ p)

  σ-inj : Inj σ
  σ-inj {F.zero} {F.zero} _ = refl
  σ-inj {F.zero} {F.suc q} e = ⊥-elim (punchInᵢ≢i m (τ q) (P.sym e))
  σ-inj {F.suc p} {F.zero} e = ⊥-elim (punchInᵢ≢i m (τ p) e)
  σ-inj {F.suc p} {F.suc q} e = cong F.suc (τ-inj (punchIn-injective m (τ p) (τ q) e))

  σ-mono : Mono σ J
  σ-mono {F.zero} {q} _ = m-min (σ q)
  σ-mono {F.suc p} {F.zero} ()
  σ-mono {F.suc p} {F.suc q} (s≤s p≤q) = τ-mono p≤q
