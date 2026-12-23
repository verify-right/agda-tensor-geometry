{-# OPTIONS --safe --without-K #-}
-- The point-list cut tree of the five points of Arithmetic.CutTreeExample.
--
-- Z = (0,0), (2,0), (2,2), (0,2), (1,1); the line y = x carries
-- (0,0), (2,2), (1,1). The seam extremes (0,0) and (2,2) are listed as
-- points, not as indices of a fixed universe. Y⁺ = (0,2),(0,0),(2,2) and
-- Y⁻ = (2,0),(0,0),(2,2) have 3 < 5 points.
module Arithmetic.PointCutTreeExample where

open import Arithmetic.PointCutTree
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (_∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Pointwise using (Pointwise)
open import Data.List.Properties using (≡-dec)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (_,_; _×_)
import Data.Product.Properties as ×
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _≤ᵇ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module _ where
  pt : ℚ → ℚ → Point
  pt x y = x , y

  c₀ c₁ c₂ c₃ c₄ : Point
  c₀ = pt 0ℚ 0ℚ
  c₁ = pt ((+ 2) / 1) 0ℚ
  c₂ = pt ((+ 2) / 1) ((+ 2) / 1)
  c₃ = pt 0ℚ ((+ 2) / 1)
  c₄ = pt ((+ 1) / 1) ((+ 1) / 1)

  full : List Point
  full = c₀ ∷ c₁ ∷ c₂ ∷ c₃ ∷ c₄ ∷ []

  -- Sign of y - x.
  sign : Point → Sign
  sign (x , y) = go (Q.<-cmp x y)
    where
    open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
    go : Tri (x Data.Rational.Base.< y) (x ≡ y) (y Data.Rational.Base.< x) → Sign
    go (tri< _ _ _) = ⊕
    go (tri≈ _ _ _) = 0s
    go (tri> _ _ _) = ⊖

  ne : c₀ ≡ c₂ → ⊥
  ne ()

  theCut : PCut full
  theCut = record
    { sg = sign ; E = c₀ ∷ c₂ ∷ [] ; E≤2 = s≤s (s≤s z≤n)
    ; E-line = refl ∷ refl ∷ []
    ; p = c₀ ; q = c₂ ; p≢q = ne
    ; p∈ = here refl ; q∈ = there (there (here refl))
    ; p-line = refl ; q-line = refl
    ; a = c₃ ; b = c₁
    ; a∈ = there (there (there (here refl))) ; b∈ = there (here refl)
    ; a⁺ = refl ; b⁻ = refl }

  choose : ∀ Z → Maybe (PCut Z)
  choose Z = pick Z (≡-dec (×.≡-dec Q._≟_ Q._≟_) Z full)
    where
    pick : ∀ Z → Dec (Z ≡ full) → Maybe (PCut Z)
    pick .full (yes refl) = just theCut
    pick Z (no _) = nothing

  tree : PTree full
  tree = build choose full

-- The tree: one cut, two leaves with the seam points listed explicitly.
example : build choose full ≡ node theCut (leaf (c₃ ∷ c₀ ∷ c₂ ∷ [])) (leaf (c₁ ∷ c₀ ∷ c₂ ∷ []))
example = refl

-- All node points, with repetitions: the input of the flattening.
example-sites : length (sites (build choose full)) ≡ 11
example-sites = refl
