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

open import Algebra.CostAnswerBisect M R D L using (bisect; Tight)
open import Algebra.CostAnswerBound M R D L using (B; F)
open import Algebra.CostContinuationLower M R D L using (A)
open import Algebra.CostContinuation A using (J)
open import Algebra.CostContinuationValid M R A using (J-all)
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
open import Data.Rational.Base using (0ℚ; ½; _+_; _*_; -_; Positive; _≤_; _<_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; pos*pos⇒pos; _≤?_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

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

-- Brackets of width ε/2, one for each index, sequenced by J-all.
-- An index whose upper endpoint lies below its bound answers in A.
collect : ∀ {n} (a : Fin n → Carrier) (s u : Fin n → ℚ) →
          (∀ i → B (a i) (s i)) → (∀ i → F (a i) (u i)) →
          ∀ ε .{{_ : Positive ε}} → J (∀ i → Tight (a i) (½ * ε))
collect a s u b h ε =
  J-all (λ i → bisect {a = a i} {s = s i} {u = u i} {η = ½ * ε}
                  {{pos*pos⇒pos ½ ε}} (b i) (h i))

-- An unsupported index contributes the value 0.  A supported index keeps s.
ignored : Bool → ℚ → ℚ
ignored false _ = 0ℚ
ignored true s = s

ignored-zero : ∀ s → ignored false s ≡ 0ℚ
ignored-zero _ = refl

-- A failed decidable row check is an element of A, returned by escape.
check≤ : ∀ q r → (¬ (q ≤ r) → A) → J (q ≤ r)
check≤ q r bad k with q ≤? r
... | yes le = k le
... | no ¬le = bad ¬le

-- A bracket of width ε/2 deviates by at most ε/2.
-- The sum of two such brackets deviates by at most ε.
dev-half : ∀ {s u ε} → u ≤ s + ½ * ε → u + - s ≤ ½ * ε
dev-half {s} {u} {ε} le =
  ≤-trans (+-mono-≤ le (≤-refl { - s}))
          (≤-reflexive (eq s ε))
  where
    eq : ∀ s ε → (s + ½ * ε) + - s ≡ ½ * ε
    eq = solve-∀

dev-sum : ∀ {s₁ u₁ s₂ u₂ ε} → u₁ ≤ s₁ + ½ * ε → u₂ ≤ s₂ + ½ * ε →
          u₁ + u₂ ≤ (s₁ + s₂) + ε
dev-sum {s₁} {s₂ = s₂} {ε = ε} le₁ le₂ =
  ≤-trans (+-mono-≤ le₁ le₂) (≤-reflexive (eq s₁ s₂ ε))
  where
    eq : ∀ s₁ s₂ ε → (s₁ + ½ * ε) + (s₂ + ½ * ε) ≡ (s₁ + s₂) + ε
    eq = solve-∀
