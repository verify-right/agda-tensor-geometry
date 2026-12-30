{-# OPTIONS --safe --without-K #-}
-- Iterating the answer-valued pin extension.
--
-- CostAnswerSync uses a local answer: a cost of the new class a below s.
-- A relative bound converts every such cost into the fixed answer A.
-- Conversely, escape supplies any local answer. This allows successive
-- extensions to use different a and s without changing the final answer.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Level using (_⊔_)

module Algebra.CostAnswerAlternative {c ℓ p} (M : CommutativeMonoid c ℓ) where

open CommutativeMonoid M using (Carrier; _≈_; ε; _∙_)
import Algebra.CostAnswerBound as Bound
import Algebra.CostContinuationValid as V
import Algebra.CostContinuationUp as Up
import Algebra.CostAnswerReadout as Readout
import Algebra.CostAnswerFinal as Relative
open import Data.Rational.Base using (ℚ; _+_; _<_; 0ℚ; ½; _*_; Positive; positive)
open import Data.Rational.Properties using (pos*pos⇒pos; <⇒≤)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.Sum.Base using (_⊎_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁺; ∈-tabulate⁻)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ)
open import Arithmetic.PinTableSystem using (Diagram; Rule; choices-complete)

-- The answer refers to the original cost relation, even after every pin.
module _ (R : CostRelation M p) {n : ℕ} (xs : Fin n → Carrier) (D : Diagram n) where
  open Diagram D
  private module First = Bound M R (xs iD) L
  open First using (A)
  open Relative M A
  open import Algebra.CostContinuation A using (J)
  open Readout M R (xs iD) L using (Exact; RelaxedAt; readout)
  open CostRelation R using (C)
  private module Initial = V M R A

  record Input : Set (c ⊔ ℓ ⊔ p) where
    field
      prices : ∀ i → Σ ℚ (C (xs i))
      unitEq : xs i0 ≈ ε
      highOk : ∀ {i u} → (i , u) ∈ highs → C (xs i) u
      sumOk  : ∀ {i j k} → (i , j , k) ∈ sums → xs k ≈ xs i ∙ xs j
      ruleOk : ∀ {ρ} → ρ ∈ rules → Initial.Valid {Rule.k ρ}
        (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ)

  module _ (I : Input) where
    open Input I

    private
      module U = Up M R A
      u = proj₁ (prices iD)
      hu = U.C⇒H {xs iD} {u} (proj₂ (prices iD))
      module E = Extend (start R) (xs iD) {L} {u} First.below hu
      T = E.extended
      first : Extends (start R) T
      first = one-step (start R) (xs iD) {L} {u} First.below hu

      listed : ∀ {x} → x ∈ tabulate xs → Σ ℚ (Closed.C T x)
      listed m with ∈-tabulate⁻ {f = xs} m
      ... | i , refl = proj₁ (prices i) , Extends.incl first {xs i} {proj₁ (prices i)}
        (U.C⇒H {xs i} {proj₁ (prices i)} (proj₂ (prices i)))

      halves : ∀ e → ½ * e + ½ * e ≡ e
      halves = solve-∀

    approx : ∀ e → 0ℚ < e → J (RelaxedAt D e)
    approx e ep k = prepare T (tabulate xs) listed finish
      where
        d = ½ * e
        instance
          pd : Positive d
          pd = pos*pos⇒pos ½ e {{positive ep}}
        open import Data.Rational.Properties using (positive⁻¹)

        finish : Σ Closed (λ Z → Extends T Z × (∀ {x} → x ∈ tabulate xs → Ready Z x)) → A
        finish (Z , ext , done) = Initial.J-all
          {m = n} {P = λ i → Entry Z (xs i) d}
          (λ i → bracket Z (xs i) (done (∈-tabulate⁺ i)) (available i) d) emit
          where
            module Last = Closed Z
            all-ext = chain first ext

            lift : ∀ {x r} → C x r → Last.C x r
            lift {x} {r} h = Extends.incl all-ext {x} {r} (U.C⇒H {x} {r} h)

            available : ∀ i → Σ ℚ (Last.C (xs i))
            available i = proj₁ (prices i) , lift (proj₂ (prices i))

            valid : ∀ {ρ} → ρ ∈ rules → Last.Valid {Rule.k ρ}
              (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ)
            valid {ρ} m = Extends.rules all-ext {Rule.k ρ} {xs (Rule.xi ρ)} {Rule.r ρ}
              {λ l → xs (Rule.yi ρ l)} {Rule.ss ρ}
              (Initial.valid-cont {Rule.k ρ} {xs (Rule.xi ρ)} {Rule.r ρ}
                {λ l → xs (Rule.yi ρ l)} {Rule.ss ρ} (ruleOk m))

            emit : (∀ i → Entry Z (xs i) d) → A
            emit entries = Y.relaxed unitEq
              (Extends.bound all-ext {ε} {0ℚ} First.unit-P (First.unit-B {u} hu))
              (Extends.bound ext {xs iD} {L} E.new-pin E.new-bound)
              (λ m → lift (highOk m)) sumOk valid
              (λ sat → k ((Y.σ , Y.winsOf rules) , choices-complete D _ ,
                Y.v , λ {r} m → All.lookup sat m))
              where module Y = Rows Z xs D d e (halves e) (<⇒≤ (positive⁻¹ d)) entries

    alternative : Exact D ⊎ A
    alternative = readout D approx
