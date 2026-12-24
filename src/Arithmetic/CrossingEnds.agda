{-# OPTIONS --safe --without-K #-}
-- Two points x₁ ≠ x₂ that are the ends of the chord [c₁, c₂] up to order lie on segments between
-- points of Z, if c₁ and c₂ do.
--
-- Used by Arithmetic.EdgeCutCrossingEdge with x₁, x₂ the ordered crossings of a line with conv Z and
-- c₁, c₂ the crossings of the cut of the hull polygon of Z.
module Arithmetic.CrossingEnds where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open Calc QPlane using (Conv)

private
  -- α + β = 1 gives α·x + β·x = x.
  merge : ∀ {α β : ℚ} (x : Point) → α + β ≡ 1ℚ → add (scale α x) (scale β x) ≡ x
  merge {α} {β} (x₁ , x₂) e = cong₂ _,_ (l α β x₁ e) (l α β x₂ e)
    where
    l : ∀ α β x → α + β ≡ 1ℚ → α * x + β * x ≡ x
    l α β x e = trans (sym (Q.*-distribʳ-+ x α β)) (trans (cong (_* x) e) (Q.*-identityˡ x))

-- The two crossings x₁, x₂ are the points c₁, c₂ of the cut of the hull polygon, up to order.
-- Each of c₁, c₂ lies on a segment between sites of Z; hence so do x₁, x₂.
-- The data are module parameters, so no computed term is normalised.
module Ends (Z : List Point) (x₁ x₂ c₁ c₂ : Point) (neq : x₁ ≡ x₂ → ⊥)
  (ch₁ : ∃ λ α → ∃ λ β → α + β ≡ 1ℚ × x₁ ≡ add (scale α c₁) (scale β c₂))
  (ch₂ : ∃ λ α → ∃ λ β → α + β ≡ 1ℚ × x₂ ≡ add (scale α c₁) (scale β c₂))
  (ident : (c₁ ≡ c₂ → ⊥) → (x₁ ≡ c₁ × x₂ ≡ c₂) ⊎ (x₁ ≡ c₂ × x₂ ≡ c₁))
  (e₁ : ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) c₁)
  (e₂ : ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) c₂) where

  private
    -- If c₁ = c₂ the chord is a point, so both crossings equal it.
    pinch : c₁ ≡ c₂ → ∀ {x} → (∃ λ α → ∃ λ β → α + β ≡ 1ℚ × x ≡ add (scale α c₁) (scale β c₂)) → x ≡ c₁
    pinch e (α , β , s , refl) = trans (cong (λ y → add (scale α c₁) (scale β y)) (sym e)) (merge {α} {β} c₁ s)

    nc : c₁ ≡ c₂ → ⊥
    nc e = neq (trans (pinch e ch₁) (sym (pinch e ch₂)))

    pick : ∀ {x} → (x ≡ c₁ ⊎ x ≡ c₂) → ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) x
    pick (inj₁ refl) = e₁
    pick (inj₂ refl) = e₂

    ends : (x₁ ≡ c₁ ⊎ x₁ ≡ c₂) × (x₂ ≡ c₁ ⊎ x₂ ≡ c₂)
    ends with ident nc
    ... | inj₁ (f₁ , f₂) = inj₁ f₁ , inj₂ f₂
    ... | inj₂ (f₁ , f₂) = inj₂ f₁ , inj₁ f₂

  edge : ∀ {x} → x ∈ x₁ ∷ x₂ ∷ [] → ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) x
  edge (here refl) = pick (proj₁ ends)
  edge (there (here refl)) = pick (proj₂ ends)


-- Transport of the chord data along an equality of the crossing.
drop-chord : ∀ {c₁ c₂ x y : Point} → y ≡ x →
  (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × x ≡ add (scale α c₁) (scale β c₂)) →
  ∃ λ α → ∃ λ β → α + β ≡ 1ℚ × y ≡ add (scale α c₁) (scale β c₂)
drop-chord e (α , β , _ , _ , s , f) = α , β , s , trans e f

-- Transport of the identification of the ends along equalities.
ident-map : ∀ {x₁ x₂ y₁ y₂ c₁ c₂ : Point} → x₁ ≡ y₁ → x₂ ≡ y₂ →
  (y₁ ≡ c₁ × y₂ ≡ c₂) ⊎ (y₁ ≡ c₂ × y₂ ≡ c₁) → (x₁ ≡ c₁ × x₂ ≡ c₂) ⊎ (x₁ ≡ c₂ × x₂ ≡ c₁)
ident-map e₁ e₂ (inj₁ (f₁ , f₂)) = inj₁ (trans e₁ f₁ , trans e₂ f₂)
ident-map e₁ e₂ (inj₂ (f₁ , f₂)) = inj₂ (trans e₁ f₁ , trans e₂ f₂)
