{-# OPTIONS --safe --without-K #-}

-- The standard basis theorem for the integral Specht module of a partition shape.
--
-- In the permutation module on tabloids (`Arithmetic.TabloidModule`), for a partition shape:
--   * `standard-spans`: the polytabloid of a column-standard tableau is a ℤ-combination of
--     polytabloids of standard tableaux;
--   * `standard-independent`: a vanishing ℤ-combination of polytabloids of distinct standard
--     tableaux has all coefficients 0.
--
-- Spanning is `Arithmetic.StraightenPolytabloids.straighten-all`, proved for every
-- representation with tabloid vectors, applied to the permutation module.  Independence is
-- `Arithmetic.StandardPolytabloidIndependence`, stated there for the coordinate functions
-- `coef`.  `polytabloid-coordinate` identifies the two: the coordinate of e_t at a tabloid r is
-- `coef (pos t) r`.
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682
-- (1978), Theorem 8.4.

module Arithmetic.StandardPolytabloidBasis where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.ColumnGroup using (ColumnGroup)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.PolytabloidStraightening using (e)
open import Arithmetic.PolytabloidTriangular using (coef; term; sumZ; pick; sgnZ; _≈T?_)
open import Arithmetic.PolytabloidVector using (polytabloid; b; act-b)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction using (SPerm)
open import Arithmetic.SignedRepresentation using (module Representation)
open import Arithmetic.StandardPolytabloidIndependence using (comb; Distinct; standard-polytabloids-independent)
open import Arithmetic.StraighteningSetoid using (ZModuleₛ; Straight; ⟦_⟧)
open import Arithmetic.StraightenPolytabloids using (straighten-all)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid)
import Arithmetic.TabloidModule as TM
open import Arithmetic.ZActionModule using (toZModule)

------------------------------------------------------------------------
-- The coordinates of a polytabloid

module _ {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) where
  open TM n ℓ
  open Representation tabloidModule using (act)

  private
    neg-pick : ∀ {P : Set} (d : Dec P) → - pick d (+ 1) ≡ pick d (sgnZ true)
    neg-pick (yes _) = refl
    neg-pick (no _)  = refl

    -- the summand sgn σ · σ·b_t at the tabloid r
    term-coordinate : ∀ σ r →
      proj₁ (Signed.term group (act σ) (b tabloidModule tabloidVectors pos)) r ≡ term pos r σ
    term-coordinate σ r with SPerm.sign σ
    ... | false = act-b tabloidModule tabloidVectors pos σ r
    ... | true  = trans (cong -_ (act-b tabloidModule tabloidVectors pos σ r)) (neg-pick (_ ≈T? r))

  signed-sum-coordinate : ∀ C r →
    proj₁ (polytabloid tabloidModule tabloidVectors pos C) r ≡ sumZ (map (term pos r) C)
  signed-sum-coordinate []      r = refl
  signed-sum-coordinate (σ ∷ C) r = cong₂ _+_ (term-coordinate σ r) (signed-sum-coordinate C r)

  polytabloid-coordinate : ∀ r →
    proj₁ (polytabloid tabloidModule tabloidVectors pos (ColumnGroup ℕP._≟_ pos)) r ≡ coef pos r
  polytabloid-coordinate = signed-sum-coordinate (ColumnGroup ℕP._≟_ pos)

------------------------------------------------------------------------
-- The theorem for a partition shape

module _ (cs : Shape) (P : Partition cs) where
  open Lex (size cs)
  open Tableaux (cell cs)

  private
    rowBound : ∀ i → proj₂ (cell cs i) <ℕ colLen cs 0
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    pos : Tableau → Fin (size cs) → Fin (colLen cs 0) × ℕ
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)

    module T = TM (size cs) (colLen cs 0)

  -- the permutation module, as a ℤ-module
  M : ZModuleₛ _ _
  M = toZModule T.scalars

  -- the polytabloid of a column-standard tableau
  polytabloidOf : CT → ZModuleₛ.V M
  polytabloidOf = e cs T.tabloidModule T.scalars T.tabloidVectors pos (λ t → ColumnGroup ℕP._≟_ (pos t))

  standard-spans : ∀ u → Straight M polytabloidOf (λ s → Standard (proj₁ s)) _≺_ u
  standard-spans = straighten-all cs P T.tabloidModule T.scalars T.torsionFree T.tabloidVectors

  -- forget the proofs of column-standardness
  tableaux : List (ℤ × CT) → List (ℤ × Tableau)
  tableaux = map (λ p → proj₁ p , proj₁ (proj₂ p))

  -- Σ c_k e_{t_k}
  combination : List (ℤ × CT) → ZModuleₛ.V M
  combination = ⟦_⟧ M polytabloidOf

  combination-coordinate : ∀ l r → proj₁ (combination l) r ≡
    comb (cell cs) rowBound (cell-inj cs) (tableaux l) r
  combination-coordinate []            r = refl
  combination-coordinate ((c , t) ∷ l) r =
    cong₂ _+_ (cong (c *_) (polytabloid-coordinate (pos (proj₁ t)) r)) (combination-coordinate l r)

  standard-independent : ∀ l →
    All (λ p → Standard (proj₁ (proj₂ p))) l → Distinct (cell cs) rowBound (cell-inj cs) (tableaux l) →
    ZModuleₛ._≈_ M (combination l) (ZModuleₛ.0v M) →
    All (λ p → proj₁ p ≡ + 0) l
  standard-independent l std distinct vanishes =
    AllP.map⁻ (standard-polytabloids-independent (cell cs) rowBound (cell-inj cs) (tableaux l) (AllP.map⁺ std) distinct
      (λ r → trans (sym (combination-coordinate l r)) (vanishes r)))
