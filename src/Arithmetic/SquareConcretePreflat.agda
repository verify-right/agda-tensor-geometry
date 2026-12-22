{-# OPTIONS --safe --without-K #-}
-- Price of the paired target, at most the price of the supply tensor.
--
-- SquareActionLead.At.leading is the entrywise Lead (6n²) relation for the
-- action of SquarePolynomialMaps.At.maps on SquareSupplyTensor.At.S. The
-- centre matrix is C h k = entry w (toℕ h, toℕ k). The scalar embedding in
-- that action is Polynomial.ListRing.const. ListMapDegeneration.laws takes
-- that same map as its coefficient embedding, so leading is the action
-- hypothesis of SquarePreflatBound.Prices.Five.
-- The index (combine 0 0, combine 0 0, combine 0 0, combine 0 0, 0) lies
-- on the output: q = suc n, so Fin q and Fin 1 are inhabited. SquarePairedTarget.one
-- sends it to 1#. Under 1# ≉ 0# the entry is not zero. Five.compared is then
-- price U ≤ price S. The ordered monoid, the price laws and splitting of a
-- zero product remain hypotheses. This is not the fixed-alphabet price theorem.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- The citation identifies the square. The price theorem is not claimed.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquareConcretePreflat {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (R : CommutativeRing r ℓ)
  (one≉zero : let open CommutativeRing R using (1#; 0#) renaming (_≈_ to _≈ᴿ_)
              in ¬ (1# ≈ᴿ 0#))
  where

open import Data.Fin.Base using (Fin; combine; toℕ) renaming (zero to fzero)
open import Data.List.Base using (List; length; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _<_)
open import Data.Product.Base using (_,_) renaming (_×_ to _×ᵖ_)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.CopyRestriction
  (CommutativeRing.commutativeSemiring R) using (⟨_⟩⊗_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.SquarePairedTarget (CommutativeRing.semiring R)
  using (U; one; output)
open import Arithmetic.SquareWeights R using (Weight)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R)
  using (Tensor; Index)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (power)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R)
  using (Restricts)
open import Tensor.Zero (CommutativeRing.commutativeSemiring R) using (IsZero)
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareActionLead R as Lead
import Arithmetic.SquarePreflatBound M _≤_ ≤-reflexive ≤-trans ∙-mono R as Bound

private
  module K = CommutativeRing R

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (price : ∀ {ds} → Tensor ds → Carrier)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
     Restricts S T → ¬ IsZero T → price T ≤ price S)
  (lower : ∀ {ds} (T : Tensor ds) k → ¬ IsZero (power T (suc k)) →
     (suc k × price T) ≤ price (power T (suc k)))
  (upper : ∀ {ds} (T : Tensor ds) k →
     price (power T (suc k)) ≤ (suc k × price T))
  (shared : ∀ {e es} (T : Tensor (e ∷ es)) n →
     price (⟨ (suc n) ^ length es ⟩⊗ T) ≤ (price T ∙ charge (B (length es) n)))
  where

  private
    module BP = Bound.Prices arch charge group floor price kept lower upper shared

  -- The square of SquareActionLead.At. `split` is not proved.
  module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
            (r : Fin (length as)) (er : toℕ r ≡ 2 * n)
            (enough : 4 * n < length as) (w : Weight (ℕ ×ᵖ ℕ))
            (split : ∀ x y → x K.* y K.≈ K.0# →
              (x K.≈ K.0#) ⊎ (y K.≈ K.0#)) where

    private
      module X = Collapse.At as sep n r er enough w
      module Y = Lead.At as sep n r er enough w
    open X using (q; maps; S; C)
    open Y using (leading)

    a α b β : Fin q
    a = fzero {n}
    α = fzero {n}
    b = fzero {n}
    β = fzero {n}

    out : Fin 1
    out = fzero {zero}

    entry : Index (output q)
    entry = combine a α , combine a α , combine b β , combine b β , out , tt

    -- `one` gives 1#, so 1# ≉ 0# rejects a zero at this index.
    nz : ¬ (U {q} entry K.≈ K.0#)
    nz eq = one≉zero (K.trans (K.sym (one a α b β out)) eq)

    private
      module Cmp = BP.Five n maps (S C) (U {q}) leading split entry nz

    compared : price (U {q}) ≤ price (S C)
    compared = Cmp.compared
