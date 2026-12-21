{-# OPTIONS --safe --without-K #-}
-- The ℕ Kronecker delta and the Fin identity matrix agree on a finite alphabet.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 , uses a label delta that
-- is 1 on equal labels and 0 otherwise. `Leading.δ` (`Arithmetic.SquareLeadingTerm`) is
-- that delta on ℕ, over any commutative ring. `I` (`Matrix.Base`) is the same delta on
-- `Fin`, as used by the square-tensor centre (`Arithmetic.SquareStar`). For i, j : Fin q,
--   δ (toℕ i) (toℕ j) ≈ I i j                                            (`δ≈I`).
-- `toℕ` is injective (`Data.Fin.Properties.toℕ-injective`), so distinct Fin indices have
-- distinct natural images. The diagonal value of `I` is `SquareStar.I-diag`; the
-- off-diagonal value is `SquareStar.I-off`. This compares the two deltas. It is not the
-- five-leg identity of Theorem 7.8.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareDeltaFin {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (_≈_; 1#; sym; trans; reflexive; semiring)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective) renaming (_≟_ to _≟F_)
open import Data.Nat.Properties using (_≟_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Matrix.Base semiring using (I)
open import Arithmetic.SquareLeadingTerm using (module Leading)
open Leading R using (δ; pick-hit; pick-miss)
open import Arithmetic.SquareStar semiring using (I-diag; I-off)

-- Equal indices give 1# on both sides; unequal indices give 0# on both sides.
δ≈I : ∀ {q} (i j : Fin q) → δ (toℕ i) (toℕ j) ≈ I i j
δ≈I i j with i ≟F j
... | yes refl =
  trans (reflexive (pick-hit {x = 1#} refl (toℕ i ≟ toℕ i))) (sym (I-diag i))
... | no i≢j =
  trans (reflexive (pick-miss {x = 1#} (λ eq → i≢j (toℕ-injective eq)) (toℕ i ≟ toℕ j)))
        (sym (I-off i≢j))
