{-# OPTIONS --safe --without-K #-}
-- Relative continuation bounds for one fixed answer.
--
-- The answer type is CostContinuationLower.A for the original cost C, the
-- class D and the endpoint L: an original cost of D strictly below L.
-- For a cost predicate F,
--
--   B F a s = ∀ r < s. F a r → A
--   P F a   = ∀ s. B F a s → ∀ x r. F (x ∙ a) r → F x (r − s).
--
-- F starts as CostContinuationRel.continuation, the continuation saturation
-- H x r = ∀ δ > 0. J (C x (r + δ)).  J is the continuation monad of
-- Algebra.CostContinuation (Moggi, Notions of computation and monads,
-- Information and Computation 93 (1991), 55–92,
-- https://doi.org/10.1016/0890-5401(91)90052-4).
--
-- B H ε 0 follows from any available cost H D u.  At H ε r with r < 0, add
-- enough copies of that negative unit cost to u that the sum is strictly
-- below L, then apply CostContinuationLower.below.  The count is past
-- max(0, (u − L)/(− r)), from the Archimedean property of ℚ.
--
-- J (H x r) yields H x r by feeding the slack through,
-- join h δ k = h (λ p → p δ k).  This is not vanishing-slack stability.
-- An answer therefore yields every continuation cost, by join after escape.
-- The monoid unit is relatively pinned: if s > 0 then H ε 0 and B give an
-- answer; if s ≤ 0 then right identity and upward closure raise r to r − s.
--
-- CostContinuationPin.LowerBound is the order statement ∀ u. H a u → s ≤ u.
-- It is not B.  If A is inhabited then escape gives H a r for every r, so B
-- holds at every s, while s ≤ s − 1 fails.  No excluded middle is used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Rational.Base using (ℚ)

module Algebra.CostAnswerBound {c ℓ p}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (D : CommutativeMonoid.Carrier M)
  (L : ℚ)
  where

open import Algebra.CostContinuationLower M R D L using (A; below) public
open import Algebra.CostContinuation A using (J; escape)
open import Algebra.CostContinuationRel M R A using (continuation)
open import Algebra.CostSaturation using (natQ)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RationalArchimedean using (ℚ-arch)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (_+_; _*_; -_; 0ℚ; Positive; _≤_; _<_)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-monoʳ-<; +-identityˡ; +-identityʳ
        ; +-inverseʳ; neg-antimono-≤; <⇒≤; ≮⇒≥; positive⁻¹; +-monoˡ-<)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; cong; refl) renaming (sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Data.Rational.Properties using (_<?_)

open CommutativeMonoid M using (Carrier; _∙_; ε; _≈_; sym; identityˡ; identityʳ)
open CostRelation continuation
  renaming (C to F; cong to F-cong; up to F-up; unit to F-unit; add to F-add)
  public

-- A strict continuation cost below s answers.
B : Carrier → ℚ → Set _
B a s = ∀ r → r < s → F a r → A

-- A bound s cancels by lowering the threshold.
P : Carrier → Set _
P a = ∀ s → B a s → ∀ {x r} → F (x ∙ a) r → F x (r + - s)

-- J-stability of a slack-indexed continuation cost.  Not H-stable.
join : ∀ {x r} → J (F x r) → F x r
join h δ k = h (λ p → p δ k)

-- An answer is a continuation cost at every threshold.
from-A : ∀ {x r} → A → F x r
from-A {x} {r} a = join {x} {r} (escape {X = F x r} a)

private
  nq : ℕ → ℚ
  nq = natQ M

  -- natQ and ℕ→ℚ are the same iteration of 1ℚ +_.
  nq≡ : ∀ n → nq n ≡ ℕ→ℚ n
  nq≡ zero = refl
  nq≡ (suc n) = cong (1ℚ +_) (nq≡ n)
    where open import Data.Rational.Base using (1ℚ)

  neg0 : - 0ℚ ≡ 0ℚ
  neg0 = ≡-trans (≡-sym (+-identityˡ (- 0ℚ))) (+-inverseʳ 0ℚ)

  scale : ∀ {r} → F ε r → ∀ n → F ε (nq n * r)
  scale {r} hr ℕ.zero = F-up F-unit (≤-reflexive (zero-mul r))
    where zero-mul : ∀ r → 0ℚ ≡ 0ℚ * r
          zero-mul = solve-∀
  scale {r} hr (suc n) =
    F-cong {ε ∙ ε} {ε} {nq (suc n) * r} (identityˡ ε)
      (F-up {ε ∙ ε} {nq n * r + r} {nq (suc n) * r}
         (F-add {ε} {ε} {nq n * r} {r} (scale hr n) hr)
         (≤-reflexive (≡-sym (suc-mul (nq n) r))))
    where
      open import Data.Rational.Base using (1ℚ)
      suc-mul : ∀ q r → (1ℚ + q) * r ≡ q * r + r
      suc-mul = solve-∀

  0<− : ∀ {r} → r < 0ℚ → 0ℚ < - r
  0<− {r} r<0 =
    subst (0ℚ <_) (+-identityˡ (- r))
      (≤-<-trans (≤-reflexive (≡-sym (+-inverseʳ r))) (+-monoˡ-< (- r) r<0))
    where open import Data.Rational.Properties using (≤-<-trans)

-- Any available cost of D makes every negative continuation cost of the unit answer.
unit-B : ∀ {u} → F D u → B ε 0ℚ
unit-B {u} hu r r<0 hr = below ρ ρ<L moved
  where
    q : ℚ
    q = - r
    0<q : 0ℚ < q
    0<q = 0<− r<0
    D0 : ℚ
    D0 = u + - L
    arch = ℚ-arch q D0 0<q
    N : ℕ
    N = suc (proj₁ arch)
    QN≤ : D0 ≤ nq N * q
    QN≤ = subst (D0 ≤_) (cong (_* q) (≡-sym (nq≡ N))) (proj₂ arch)
    K : ℕ
    K = suc N
    qK : nq K * q ≡ nq N * q + q
    qK = suc-mul (nq N) q
      where
        open import Data.Rational.Base using (1ℚ)
        suc-mul : ∀ a b → (1ℚ + a) * b ≡ a * b + b
        suc-mul = solve-∀
    paid : D0 + q ≤ nq K * q
    paid = ≤-trans (+-mono-≤ QN≤ (≤-refl {q})) (≤-reflexive (≡-sym qK))
    ρ : ℚ
    ρ = u + nq K * r
    same : ρ ≡ u + - (nq K * q)
    same = cong (u +_) (≡-trans (cong (nq K *_) (neg-q r)) (distrib (nq K) q))
      where
        neg-q : ∀ r → r ≡ - (- r)
        neg-q = solve-∀
        distrib : ∀ a b → a * (- b) ≡ - (a * b)
        distrib = solve-∀
    drop : u + - (nq K * q) ≤ u + - (D0 + q)
    drop = +-mono-≤ (≤-refl {u}) (neg-antimono-≤ paid)
    ends : u + - (D0 + q) ≡ L + r
    ends = solve-∀′ u L r
      where solve-∀′ : ∀ u L r → u + - ((u + - L) + - r) ≡ L + r
            solve-∀′ = solve-∀
    ρ≤ : ρ ≤ L + r
    ρ≤ = ≤-trans (≤-reflexive same) (≤-trans drop (≤-reflexive ends))
    ρ<L : ρ < L
    ρ<L = ≤-<-trans ρ≤ (subst (L + r <_) (+-identityʳ L) (+-monoʳ-< L r<0))
      where open import Data.Rational.Properties using (≤-<-trans)
    moved : F D ρ
    moved = F-cong {D ∙ ε} {D} {ρ} (identityʳ D)
              (F-add {D} {ε} {u} {nq K * r} hu (scale hr K))

-- The monoid unit is relatively pinned for H.
unit-P : P ε
unit-P s b {x} {r} hx with 0ℚ <? s
... | yes 0<s = from-A {x} {r + - s} (b 0ℚ 0<s F-unit)
... | no ¬0<s =
  F-up {x} {r} {r + - s}
    (F-cong {x ∙ ε} {x} {r} (identityʳ x) hx)
    (≤-trans (≤-reflexive (≡-sym (+-identityʳ r))) (+-mono-≤ (≤-refl {r}) 0≤-s))
  where
    s≤0 : s ≤ 0ℚ
    s≤0 = ≮⇒≥ ¬0<s
    0≤-s : 0ℚ ≤ - s
    0≤-s = subst (_≤ - s) neg0 (neg-antimono-≤ s≤0)
