{-# OPTIONS --safe --without-K #-}
-- A rule valid for a cost relation stays valid for its continuation cost.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation) and an
-- answer type A.  J is the continuation monad of Algebra.CostContinuation,
-- J X = (X → A) → A: Moggi, Notions of computation and monads, Information
-- and Computation 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4.
-- H is the continuation predicate of Algebra.CostContinuationUp,
--   H x r = ∀ δ > 0. J (C x (r + δ)).
-- Only upward closure of C is used.
--
-- A finite rule is a carrier x, a threshold r and premises (yᵢ, sᵢ) for
-- i : Fin k.  It is valid for C when, for every catalyst w and offset t,
-- a cost of each yᵢ ∙ w at sᵢ + t gives a cost of x ∙ w at r + t.  Validity
-- for the continuation cost is the same shape with H in place of C.
--
-- J sequences a finite family.  From J (P i) for every i : Fin m one obtains
-- J (∀ i → P i), by recursion on m.  The empty family feeds λ () to the
-- continuation.  A successor family applies the value at zero, recurses on
-- the remaining indices, and reassembles a function on Fin (suc m).  The
-- family is polymorphic in its level, so the premises, which live at level
-- p, can be collected.  The split is that of Algebra.CostFiniteTable.¬¬-all,
-- written by function application.
--
-- At a positive slack δ the premises are sequenced, the original rule is
-- applied at offset t + δ, and the thresholds are raised along
--   (s + t) + δ ≡ s + (t + δ)
--   r + (t + δ) ≡ (r + t) + δ.
-- The witnessed cost is passed to the continuation demanded by H.
-- This is Algebra.CostSatLift.valid-sat with J in place of double negation.
-- No excluded middle, double-negation elimination, or function extensionality
-- is used.  This is not a lower bound, a pin or a bisection.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationValid {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Algebra.CostContinuation A using (J)
open import Algebra.CostContinuationUp M R A using (H)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base using (ℚ; _+_)
open import Data.Rational.Properties using (≤-reflexive)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open CommutativeMonoid M using (Carrier; _∙_)
open CostRelation R using (C; up)

-- Finite product of continuation computations, by recursion on the size of Fin.
J-all : ∀ {b} {m} {P : Fin m → Set b} → (∀ i → J (P i)) → J (∀ i → P i)
J-all {m = ℕ.zero} _ k = k (λ ())
J-all {m = ℕ.suc m} {P = P} h k =
  h zero (λ p0 →
    J-all {P = λ i → P (suc i)} (λ i → h (suc i))
          (λ ps → k (λ { zero → p0 ; (suc i) → ps i })))

-- A finite rule valid for every catalyst w and offset t.
Valid : ∀ {k} → Carrier → ℚ → (Fin k → Carrier) → (Fin k → ℚ) → Set (c ⊔ˡ p)
Valid {k} x r ys ss = ∀ w t → (∀ i → C (ys i ∙ w) (ss i + t)) → C (x ∙ w) (r + t)

-- The same rule, read in the continuation predicate H.
ValidH : ∀ {k} → Carrier → ℚ → (Fin k → Carrier) → (Fin k → ℚ) → Set (c ⊔ˡ p ⊔ˡ ℓa)
ValidH {k} x r ys ss = ∀ w t → (∀ i → H (ys i ∙ w) (ss i + t)) → H (x ∙ w) (r + t)

valid-cont : ∀ {k x r} {ys : Fin k → Carrier} {ss : Fin k → ℚ} →
             Valid x r ys ss → ValidH x r ys ss
valid-cont {r = r} {ss = ss} v w t prem δ =
  λ κ → J-all (λ i → prem i δ) (λ cs →
    κ (up (v w (t + δ) (λ i → up (cs i) (≤-reflexive (e1 (ss i) t δ))))
           (≤-reflexive (e2 r t δ))))
  where
    e1 : ∀ s t δ → (s + t) + δ ≡ s + (t + δ)
    e1 = solve-∀
    e2 : ∀ r t δ → r + (t + δ) ≡ (r + t) + δ
    e2 = solve-∀
