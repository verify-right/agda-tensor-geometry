{-# OPTIONS --safe --without-K #-}

-- A cut only sees the points occupied by legs. If every leg lies on the
-- same side, the flattening has one row or one column. Its rank is then
-- exactly one for a nonzero tensor, even if several legs share a point.
open import Data.Nat.Base using (ℕ; _≤_)
module Arithmetic.PreflatExtremeRank (k : ℕ) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (_≟v_)
open import Arithmetic.PreflatPosition k using (Place; Leg; select; rank-at; rank-at-cong)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k using (Obj; module Obj; IsZeroᵒ)
open Obj using (shape; tensor)
open import Arithmetic.PreflatSiteRank k using (member; siteRank)
open import Arithmetic.TensorFlattening using (inS; outS; size; rk-cert)
open import Arithmetic.TensorFlatteningPure using (rk-positive)
open import Arithmetic.RationalRankEntry using (rank-rows; rank-cols)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.DecPropositional _≟v_ using (_∈?_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Function.Base using (id; _∘_; const)
open import Function.Bundles using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does-⇔; dec-true; dec-false)

siteRank-agree : ∀ (y : Place Point) X L M →
  (∀ i → (y i ∈ L → y i ∈ M) × (y i ∈ M → y i ∈ L)) →
  siteRank y X L ≡ siteRank y X M
siteRank-agree y X L M agree =
  rank-at-cong {f = member L ∘ y} {member M ∘ y}
    (λ i → does-⇔ (mk⇔ (proj₁ (agree i)) (proj₂ (agree i))) (y i ∈? L) (y i ∈? M)) id X

private
  one-col : ∀ ds → size (outS ds (select ds (const true))) ≡ 1
  one-col [] = refl
  one-col (_ ∷ ds) = one-col ds

  one-row : ∀ ds → size (inS ds (select ds (const false))) ≡ 1
  one-row [] = refl
  one-row (_ ∷ ds) = one-row ds

  constant-bound : ∀ (b : Bool) X → rank-at {Leg} (const b) id X ≤ 1
  constant-bound true X = ≤-trans
    (rank-cols (rk-cert (select (shape X) (const true)) (tensor X)))
    (≤-reflexive (one-col (shape X)))
  constant-bound false X = ≤-trans
    (rank-rows (rk-cert (select (shape X) (const false)) (tensor X)))
    (≤-reflexive (one-row (shape X)))

  constant-rank : ∀ (b : Bool) X → ¬ IsZeroᵒ X → rank-at {Leg} (const b) id X ≡ 1
  constant-rank b X nz = ≤-antisym (constant-bound b X)
    (rk-positive (select (shape X) (const b)) (tensor X) nz)

siteRank-full : ∀ (y : Place Point) X L → ¬ IsZeroᵒ X →
  (∀ i → y i ∈ L) → siteRank y X L ≡ 1
siteRank-full y X L nz full = trans
  (rank-at-cong {f = member L ∘ y} {const true} (λ i → dec-true (y i ∈? L) (full i)) id X)
  (constant-rank true X nz)

siteRank-empty : ∀ (y : Place Point) X L → ¬ IsZeroᵒ X →
  (∀ i → y i ∉ L) → siteRank y X L ≡ 1
siteRank-empty y X L nz empty = trans
  (rank-at-cong {f = member L ∘ y} {const false} (λ i → dec-false (y i ∈? L) (empty i)) id X)
  (constant-rank false X nz)
