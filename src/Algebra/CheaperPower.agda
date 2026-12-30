{-# OPTIONS --safe --without-K #-}
-- A finite diagram for a Strassen preorder. Failure of its exact
-- rational systems produces integers p,q with p/(q+1) below L and
-- an asymptotic comparison against the p-th power of the binary unit.
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Relation.Binary.Core using (Rel)

module Algebra.CheaperPower {c ℓ p} (R : CommutativeSemiring c ℓ)
    {_≲_ : Rel (CommutativeSemiring.Carrier R) p} (S : IsStrassenPreorder R _≲_) where

open CommutativeSemiring R
open IsStrassenPreorder S
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.AsymptoticCostRelation using (asymptoticCost; Price; module NatLemmas)
open import Algebra.AsymptoticNatCastLowerBound R S using (price-exists)
open import Arithmetic.PinTableSystem using (Diagram; Rule)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base as Sum using (_⊎_)
open import Data.Rational.Base using (ℚ; _<_; 1ℚ) renaming (_*_ to _*ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using (pos+nonNeg⇒pos; *-monoʳ-<-pos; ≤-<-trans)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Empty using (⊥; ⊥-elim)
open import Level using (_⊔_)
private
  κ = natCast R 2
  M = *-commutativeMonoid
  cost = asymptoticCost R S κ
  price = Price R S κ
open NatLemmas M using (nq; nq-nn)
open import Algebra.CostAnswerAlternative {p = p} M using (alternative; Input)
import Algebra.CostAnswerReadout as Read

module _ {n : ℕ} (X : Fin n → Carrier) (D : Diagram n) where
  open Diagram D
  open Read M cost (X iD) L using (Exact)

  -- The only price witnesses supplied by the caller are the prescribed
  -- upper rows. Boundedness gives an initial finite price for each label.
  record Realization : Set (c ⊔ ℓ ⊔ p) where
    field
      unit : X i0 ≈ 1#
      high : ∀ {i u} → (i , u) ∈ highs → price (X i) u
      product : ∀ {i j k} → (i , j , k) ∈ sums → X k ≈ X i * X j
      valid : ∀ {ρ} → ρ ∈ rules → ∀ w t →
        (∀ l → price (X (Rule.yi ρ l) * w) (Rule.ss ρ l +ℚ t)) →
        price (X (Rule.xi ρ) * w) (Rule.r ρ +ℚ t)

  Cheaper : Set p
  Cheaper = Σ ℕ λ a → Σ ℕ λ b →
    (nq a < nq (suc b) *ℚ L) ×
    AsymptoticLe R isPreorder mul-mono (pow R (X iD) (suc b)) (pow R κ a)

  power-or-table : Realization → Exact D ⊎ Cheaper
  power-or-table h = Sum.map₂ unpack (alternative cost X D input)
    where
    open Realization h
    input : Input cost X D
    input = record
      { prices = λ i → price-exists (X i)
      ; unitEq = unit
      ; highOk = high
      ; sumOk = product
      ; ruleOk = valid
      }
    unpack : (Σ ℚ λ r → (r < L) × price (X iD) r) → Cheaper
    unpack (r , lt , a , b , le , rep) = a , b ,
      ≤-<-trans le (*-monoʳ-<-pos (nq (suc b)) {{pos+nonNeg⇒pos 1ℚ (nq b) {{nq-nn b}}}} lt) , rep

  cheaper-power : Realization → (Exact D → ⊥) → Cheaper
  cheaper-power h bad = Sum.[ (λ t → ⊥-elim (bad t)) , (λ a → a) ] (power-or-table h)
