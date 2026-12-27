{-# OPTIONS --safe --without-K #-}

-- Straightening of polytabloids (James, LNM 682, Thm 8.4, spanning half).
--
-- Fix an abelian group V with a ℤ-action, a row basis eV : Fin ℓ → V, and for each tableau u
-- of the shape `cs` the position data `posOf u` and a column list `Cof u`.  The polytabloid
--     e u = Σ_{c ∈ Cof u} sgn c · c·b_u     in  W = (Fin n → V)
-- is `Arithmetic.PolytabloidVector.polytabloid`.  Order the column-standard tableaux by the
-- column reading order ≺ (`Arithmetic.ColumnReadOrder`, well founded).  If every
-- column-standard but non-standard u has a Garnir expansion e u ≈ Σ cₖ e uₖ with column-standard
-- uₖ ≺ u (a `Step`; `Arithmetic.GarnirStep.Garnir.garnir-step` produces it from the Garnir
-- vanishing G·e_u = 0), then every e u is a ℤ-combination of polytabloids of standard tableaux
-- (`straighten-polytabloids`).  The proof is well-founded induction
-- (`Arithmetic.StraighteningSetoid.straighten`), with equality in W pointwise.

module Arithmetic.PolytabloidStraightening where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.StraighteningSetoid using (ZModuleₛ; Straight; Step; straighten)
open import Arithmetic.ZActionModule using (ZAction; pointwise)
open import Arithmetic.SignedPermutationAction using (SPerm)
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)

module _ {lc lv : Level} (V : AbelianGroup lc lv) (Z : ZAction V) (cs : Shape) {ℓr : ℕ} {Col : Set}
         (eV : Fin ℓr → AbelianGroup.Carrier V) where
  open Tableaux (cell cs)
  private
    n = size cs
    M = pointwise (Fin n) V Z

  -- the polytabloid of a tableau, with position data and column list chosen per tableau
  module _ (posOf : Tableau → Fin n → Fin ℓr × Col) (Cof : Tableau → List (SPerm (Fin n))) where

    e : CT → ZModuleₛ.V M
    e u = polytabloid V eV (posOf (proj₁ u)) (Cof (proj₁ u))

    -- Every polytabloid of a column-standard tableau is a ℤ-combination of polytabloids of
    -- standard (column- and row-standard) tableaux, given the Garnir step at every
    -- column-standard non-standard tableau.
    straighten-polytabloids :
      (garnir : ∀ u → ¬ Standard (proj₁ u) →
         Step M e (λ s → Standard (proj₁ s)) _≺_ u) →
      ∀ u → Straight M e (λ s → Standard (proj₁ s)) _≺_ u
    straighten-polytabloids garnir =
      straighten M e (λ s → Standard (proj₁ s)) _≺_ wf-≺ total
      where
        split : ∀ u → Dec (Standard (proj₁ u)) →
          Standard (proj₁ u) ⊎ Step M e (λ s → Standard (proj₁ s)) _≺_ u
        split u (yes st) = inj₁ st
        split u (no ns)  = inj₂ (garnir u ns)

        total : ∀ u → Standard (proj₁ u) ⊎ Step M e (λ s → Standard (proj₁ s)) _≺_ u
        total u = split u (Standard? (proj₁ u))
