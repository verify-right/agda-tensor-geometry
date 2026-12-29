{-# OPTIONS --safe --without-K #-}
-- A nonzero catalyst is Strassen's asymptotic comparison.
--
-- `Algebra.CatalyticOrder.Nonzero.Cat x y` supplies k with 1 ≲ k and x·k ≳ y·k.
-- `IsStrassenPreorder.bounded` supplies k ≲ ⟨N⟩.  Those are the hypotheses of
-- `Algebra.AsymptoticCatalytic.catalytic-asymptotic`, whose conclusion is `AsymptoticLe y x`
-- (Strassen 1988, "The asymptotic spectrum of tensors", §2).  The nonzero predicate is the one
-- used by `Arithmetic.PolynomialBlockAssembly`: NZ k = Lift (1 ≲ k).  Applied to
-- `polynomial-block-rules`, this is `AsymptoticLe (L·y) (P^N)`.  The factor L stays.
module Algebra.CatalyticAsymptotic where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.AsymptoticCatalytic using (monotone; catalytic-asymptotic)
open import Algebra.CatalyticOrder using (module Nonzero)
import Algebra.CatalyticSumList as CSL
open import Relation.Binary.Core using (Rel)
open import Function.Base using (flip)
open import Level using (lower)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Product.Base using (∃; _×_; _,_; Σ; proj₁)
open import Data.List.Base using (List; map; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Vec.Base using (Vec)
import Data.Vec.Relation.Unary.All as VAll
open import Arithmetic.CatalyticMonomial using (Mono; MultiplierCert)
open import Arithmetic.TermCoefficient using (NZ; nz-one; nz-mul; nz-add; NatRules)
import Arithmetic.MonomialCatalyst as MCat
import Arithmetic.PolynomialBlockAssembly as PBA

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) (0-least : ∀ b → CommutativeSemiring.0# R ≲ b) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  open import Algebra.Properties.Semiring.Exp semiring using (_^_)
  open import Algebra.MultinomialTheorem R using (lsum; comps)
  private
    _≳_ = flip _≲_
    M = monotone R S
    NZ₀ = NZ R S 0-least
    one = nz-one R S 0-least
    mul = nz-mul R S 0-least
    add = nz-add R S 0-least

  module MC = MCat R _≳_
  open Nonzero R _≳_ M NZ₀ one mul add using (Cat)

  -- (x * k) ≳ (y * k) is (y * k) ≲ (x * k), so the asymptotic order runs from y to x.
  cat-asymptotic : ∀ {x y} → Cat x y → AsymptoticLe R isPreorder mul-mono y x
  cat-asymptotic {x} {y} (k , nz , yk≲xk) = step (bounded k)
    where
    one≲k : 1# ≲ k
    one≲k = lower nz
    step : Σ ℕ (λ N → k ≲ natCast R N) → AsymptoticLe R isPreorder mul-mono y x
    step (N , k≲N) = catalytic-asymptotic R S {x} {y} {k} {N} one≲k k≲N yk≲xk

  -- `polynomial-block-rules` returns Cat (P^N) (L·y).  The same witness is AsymptoticLe (L·y) (P^N).
  module _ {n} (X : Vec Carrier n) (nzX : VAll.All NZ₀ X)
           (rules : List (MC.Rule M NZ₀ one mul add X)) where

    block-asymptotic :
      NatRules R S 0-least X rules →
      ∀ (ps : List (ℕ × Mono n)) (pos : All (λ p → 1 ℕ.≤ proj₁ p) ps) (β : ℕ) (hβ : 1 ℕ.≤ β)
        (v : Mono n) (N : ℕ) →
      All (λ c → ∃ λ (C : MultiplierCert (map MC.Rule.rel rules) (PBA.expo R S 0-least ps c) v) →
                   PBA.Ineq R S 0-least X nzX rules ps β c C)
          (comps (length ps) N) →
      AsymptoticLe R isPreorder mul-mono
        (CSL.nat-mul R _≳_ M NZ₀ one mul add (length (comps (length ps) N)) (natCast R β * MC.monv X v))
        (lsum (PBA.ts R S 0-least X ps) ^ N)
    block-asymptotic nr ps pos β hβ v N hs =
      cat-asymptotic (PBA.polynomial-block-rules R S 0-least X nzX rules nr ps pos β hβ v N hs)
