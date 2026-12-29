{-# OPTIONS --safe --without-K #-}
-- Exact finite alternative, or an original cost below L.
--
-- The approximate branch is continuation-valued.  J is the monad of
-- Algebra.CostContinuation with answer type CostContinuationLower.A
-- (Moggi, Notions of computation and monads, Information and Computation
-- 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4).
--
-- Arithmetic.FarkasEnum.enum-robust decides a finite list of rational
-- systems: an exact solution, or one ε > 0 at which every system on the
-- list fails to have an ε-relaxed solution.  Arithmetic.PinTableSystem
-- .choices-complete puts every support and winning-target pair on that
-- list, so the exact branch is a choice of the diagram.  A maximiser of a
-- finite 0-1 selection is Arithmetic.MaxPick.pick; it chooses the winning
-- premise when a rule bracket is read out.
--
-- The gap (ε , bad) is not passed to exact-of-¬¬enum.  It is returned as
--   inj₂ (approx ε (λ (c , m , v , sat) → ⊥-elim (bad m v sat))).
-- Only the numerical contradiction is eliminated.  A failed decidable row
-- check inside approx escapes with an element of A instead.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Rational.Base using (ℚ)

module Algebra.CostAnswerReadout {c ℓ p}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (D : CommutativeMonoid.Carrier M)
  (L : ℚ)
  where

open import Algebra.CostContinuationLower M R D L using (A)
open import Algebra.CostContinuation A using (J)
open import Arithmetic.FarkasComplete using (Sat)
open import Arithmetic.FarkasEnum using (enum-robust)
open import Arithmetic.FarkasRobust using (SatRelax)
open import Arithmetic.MaxPick using (pick)
open import Arithmetic.PinTableSystem using (Diagram; Support; Wins; choices; choices-complete; system)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (0ℚ; _≤_; _<_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_)

open CommutativeMonoid M using (Carrier)

-- Every support and winning-target pair occurs in the enumerated list.
covered : ∀ {n} (Dg : Diagram n) (c : Support n × Wins (Diagram.rules Dg)) → c ∈ choices Dg
covered Dg c = choices-complete Dg c

-- The winning selected index, or none selected.  `pick` is decidable.
winning : ∀ k (on : Fin k → Bool) (score : Fin k → ℚ) →
          Σ (Fin k) (λ j → on j ≡ true × (∀ l → on l ≡ true → score l ≤ score j))
          ⊎ (∀ l → on l ≡ false)
winning = pick

-- Relaxed solution of one enumerated choice, in the shape `bad` consumes.
RelaxedAt : ∀ {n} (Dg : Diagram n) → ℚ → Set
RelaxedAt {n} Dg ε =
  Σ (Support n × Wins (Diagram.rules Dg)) (λ c →
    c ∈ choices Dg ×
    Σ (Vec ℚ n) (λ v → ∀ {r} → r ∈ system Dg (proj₁ c) (proj₂ c) → SatRelax ε v r))

-- Exact solution of one enumerated choice.
Exact : ∀ {n} (Dg : Diagram n) → Set
Exact {n} Dg =
  Σ (Support n × Wins (Diagram.rules Dg)) (λ c →
    c ∈ choices Dg ×
    Σ (Vec ℚ n) (λ v → ∀ {r} → r ∈ system Dg (proj₁ c) (proj₂ c) → Sat v r))

-- Gap branch: the continuation approximate solution at the refuting ε
-- answers, because a relaxed witness is numerically impossible.
readout : ∀ {n} (Dg : Diagram n) →
          (∀ ε → 0ℚ < ε → J (RelaxedAt Dg ε)) →
          Exact Dg ⊎ A
readout Dg approx with enum-robust (λ c → system Dg (proj₁ c) (proj₂ c)) (choices Dg)
... | inj₁ (c , m , v , sat) =
  inj₁ (c , m , v , λ {r} mem → lookup sat mem)
... | inj₂ (ε , 0<ε , bad) =
  inj₂ (approx ε 0<ε (λ (c , m , v , sat) → ⊥-elim (bad m v sat)))
