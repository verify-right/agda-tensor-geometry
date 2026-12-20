{-# OPTIONS --safe --without-K #-}
-- Exchanging two observations of a finite group G. For homomorphisms o : G → H and p : G → K of finite groups,
--     |im ⟨o,p⟩| = |im ⟨p,o⟩|                          (`exchange`)
--     |im o| · |p (ker o)| = |im p| · |o (ker p)|       (`cross`).
-- Both sides of `cross` count the index |G : ker o ∩ ker p|, through ker o or through ker p; the proof uses only
-- image counts, with no kernel groups, quotients or division.
--
-- Proof of `exchange`. Both image sizes are sums over a product setoid of the indicator of
-- "some x has (o x , p x) = (h , k)". Split them into iterated sums (`Group.FiniteProduct.sum-⊗`), swap the order of
-- summation (`Probability.Finite.total-swap`), and swap the conjunction under the existential (`∧-comm`).
-- `cross` follows by rewriting both sides with the two-observation step `Group.SuccessiveObservationsChain.step`.
module Group.ObservationExchange where

open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Data.Bool.Properties using (∧-comm)
open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.Nat.Base using (ℕ; _*_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong)
open import Probability.Finite using (Finite; total-swap)
open import Probability.FixedWeight using (count-cong)
open import Group.FiniteProduct using (sum-⊗)
open import Group.SuccessiveObservations using (nz)
import Group.SuccessiveObservationsChain as Chain
open Chain.Obs using (H; FH; f)

module _ (G : Group 0ℓ 0ℓ) (FG : Finite (Group.setoid G)) where

  private
    Obs = Chain.Obs G FG
    pair = Chain.pair G FG
    imSize = Chain.imSize G FG
    kerImage = Chain.kerImage G FG
    step = Chain.step G FG

  -- |im ⟨o,p⟩| = |im ⟨p,o⟩|.
  exchange : ∀ (o p : Obs) → imSize (pair o p) ≡ imSize (pair p o)
  exchange o p = trans (sum-⊗ (FH o) (FH p) _)
    (trans (total-swap _ (Finite.elements (FH o)) (Finite.elements (FH p)))
      (trans (Finite.sum-cong (FH p) (λ b → Finite.sum-cong (FH o) (λ a →
          cong (λ n → if-one (nz n))
            (count-cong (λ x → ∧-comm (does-at o x a) (does-at p x b)) (Finite.elements FG)))))
        (sym (sum-⊗ (FH p) (FH o) _))))
    where
    if-one : Bool → ℕ
    if-one b = if b then 1 else 0
    does-at : ∀ (q : Obs) → Group.Carrier G → Group.Carrier (H q) → Bool
    does-at q x h = does (Finite._≟_ (FH q) (f q x) h)

  -- |im o| · |p (ker o)| = |im p| · |o (ker p)|.
  cross : ∀ (o p : Obs) → imSize o * kerImage o p ≡ imSize p * kerImage p o
  cross o p = trans (sym (step o p)) (trans (exchange o p) (step p o))
