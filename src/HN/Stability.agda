{-# OPTIONS --safe --without-K #-}
-- Stability of Harder–Narasimhan flags under a change of degree (arithmetic core).
--
-- Let F₁, F₂ be the HN flags of two degree functionals D₁, D₂ (scaled integer gradings, as in
-- `HN.Objective`), and write J_k(f) = ‖f‖² − 2 ID_k(f). `HN.Objective.objective-gap` gives
--     d ≤ J₁(F₂) − J₁(F₁)     and     d ≤ J₂(F₁) − J₂(F₂),     d = d²(F₁, F₂)
-- (the squared distance of the two flags; it is the same number in both inequalities because
-- D2 is symmetric in the two flags). Adding the inequalities cancels the norms and gives
--     d²(F₁, F₂) ≤ (D₁ − D₂)(F₁) − (D₁ − D₂)(F₂)        (`stability`),
-- where ID is additive in the degree. This module proves that last step; instantiating the two
-- hypotheses with `HN.Objective.objective-gap` for two HN series is `HN.StabilityFlags`.
module HN.Stability where

open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (+-mono-≤; *-cancelˡ-≤-pos; ≤-trans; ≤-reflexive)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

private
  two : ∀ d → (+ 2) * d ≡ d + d
  two = solve-∀
  sums : ∀ n₁ n₂ a₁ a₂ b₁ b₂ →
         ((n₂ - (+ 2) * a₂) - (n₁ - (+ 2) * a₁)) + ((n₁ - (+ 2) * b₁) - (n₂ - (+ 2) * b₂))
         ≡ (+ 2) * ((a₁ - b₁) - (a₂ - b₂))
  sums = solve-∀

-- n₁ n₂ : squared norms of F₁ F₂; a₁ a₂ : D₁-integrated degrees of F₁ F₂;
-- b₁ b₂ : D₂-integrated degrees of F₁ F₂.
stability : ∀ (d n₁ n₂ a₁ a₂ b₁ b₂ : ℤ)
          → d ≤ᶻ (n₂ - (+ 2) * a₂) - (n₁ - (+ 2) * a₁)
          → d ≤ᶻ (n₁ - (+ 2) * b₁) - (n₂ - (+ 2) * b₂)
          → d ≤ᶻ (a₁ - b₁) - (a₂ - b₂)
stability d n₁ n₂ a₁ a₂ b₁ b₂ g₁ g₂ = *-cancelˡ-≤-pos d ((a₁ - b₁) - (a₂ - b₂)) (+ 2) lem
  where
  sum : (+ 2) * d ≤ᶻ ((n₂ - (+ 2) * a₂) - (n₁ - (+ 2) * a₁)) + ((n₁ - (+ 2) * b₁) - (n₂ - (+ 2) * b₂))
  sum = ≤-trans (≤-reflexive eq) (+-mono-≤ g₁ g₂)
    where eq = two d
  rhs = sums n₁ n₂ a₁ a₂ b₁ b₂
  lem : (+ 2) * d ≤ᶻ (+ 2) * ((a₁ - b₁) - (a₂ - b₂))
  lem = ≤-trans sum (≤-reflexive rhs)

-- Lipschitz form. Write d = d²(F₁,F₂) and X = (D₁−D₂)(F₁) − (D₁−D₂)(F₂). If the difference
-- functional is L-Lipschitz for the distance, X ≤ L·√d, i.e. X² ≤ L²·d for X ≥ 0. Then
-- d ≤ X gives d² ≤ X² ≤ L²·d, hence d ≤ L²: that is, d(F₁,F₂) ≤ L.
-- Everything is stated with the squared quantities d and L² (no square roots).
open import Data.Integer.Base using (NonNegative; Positive; nonNegative; -[1+_]; +≤+)
open import Data.Integer.Properties using (*-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-cancelʳ-≤-pos)
open import Data.Nat.Base as ℕ using (ℕ; suc; z≤n)

lipschitz : ∀ (d X L2 : ℤ) → 0ℤ ≤ᶻ d → d ≤ᶻ X → X * X ≤ᶻ L2 * d → 0ℤ ≤ᶻ L2 → d ≤ᶻ L2
lipschitz (+ 0) X L2 _ _ _ 0≤L2 = 0≤L2
lipschitz (+ suc n) X L2 _ d≤X XX≤L2d _ =
  *-cancelʳ-≤-pos (+ suc n) L2 (+ suc n) (≤-trans (*-monoˡ-≤-nonNeg (+ suc n) d≤X)
    (≤-trans (*-monoʳ-≤-nonNeg X {{nonNegative (≤-trans (+≤+ z≤n) d≤X)}} d≤X) XX≤L2d))
lipschitz -[1+ n ] X L2 () _ _ _
