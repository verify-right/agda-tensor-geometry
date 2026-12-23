{-# OPTIONS --safe --without-K #-}
-- Flattening a point cut tree to a cut tree over one Fin N.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Arithmetic.PointCutTree builds the tree of Lemma A.9 over lists of
-- points of ℚ², with seam points added explicitly. This module
--   1. collects every point of every node (`sites`),
--   2. removes duplicates by decidable equality of rational points,
--   3. enumerates the result as `pts : Vec Point N` with distinct entries,
--   4. sends each node list Z to the mask `maskOf pts Z` over Fin N and
--      each point cut to an Arithmetic.CutTree.Cut of that mask, with
--      sign vector `map sg pts` and seam mask `maskOf pts E`,
--   5. proves that the children of the mask cut are the masks of the
--      children (`Y⁺-mask`, `Y⁻-mask`), so that `flatten` is a tree
--      homomorphism PTree Z → CutTree (maskOf pts Z).
-- The only hypothesis is that every point of every node is in the
-- universe, which holds for the deduplicated universe of the tree.
module Arithmetic.PointCutFlatten where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
import Arithmetic.CutTree as CT
open import Arithmetic.CutTreeMeasure using () renaming (open⁺ to open⁺ᵐ; online to onlineᵐ; open⁻ to open⁻ᵐ; Y⁺ to Y⁺ᵐ; Y⁻ to Y⁻ᵐ)
open import Arithmetic.PointCutTree
open import Arithmetic.PointUniverse
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (true)
open import Data.Fin.Subset using (Subset; _∪_; ∣_∣)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; _++_; length; deduplicate; tabulate) renaming (lookup to lookupˡ)
import Data.List.Base as List
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-deduplicate⁺; ∈-deduplicate⁻)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs.Core using (_∷_; [])
open import Data.List.Relation.Unary.Unique.DecPropositional.Properties using (deduplicate-!)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Base as Vec
import Data.Vec.Properties as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst)

-- Every listed point has an index in the universe.
Covers : ∀ {N} → Vec Point N → List Point → Set
Covers pts Z = ∀ {x} → x ∈ˡ Z → ∃ λ i → lookup pts i ≡ x

module _ {N : ℕ} (pts : Vec Point N) (inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j) where
  open CT {N}

  -- The mask cut of a point cut.
  mask-cut : ∀ {Z} → PCut Z → Covers pts Z → Cut (maskOf pts Z)
  mask-cut {Z} c cov = record
    { ss = Vec.map sg pts
    ; E = maskOf pts E
    ; E≤2 = N.≤-trans (∣maskOf∣≤ pts inj E) E≤2
    ; line≥2 = line
    ; side⁺≥1 = side⁺
    ; side⁻≥1 = side⁻
    }
    where
    open PCut c
    ix : ∀ {x} → x ∈ˡ Z → Fin N
    ix m = proj₁ (cov m)
    ix-lookup : ∀ {x} (m : x ∈ˡ Z) → lookup pts (ix m) ≡ x
    ix-lookup m = proj₂ (cov m)

    -- the index of a point of L has an inside site in maskOf L
    inside-at : ∀ {L x} (j : Fin N) → lookup pts j ≡ x → x ∈ˡ L → lookup (maskOf pts L) j ≡ true
    inside-at {L} j refl m = trans (lookup-maskOf pts L j) (memSide-complete m)

    line : 2 ≤ ∣ onlineᵐ (Vec.map sg pts) (maskOf pts Z) ∣
    line = subst (λ M → 2 ≤ ∣ M ∣) (maskOf-part pts 0s sg Z)
      (2≤∣ maskOf pts (online sg Z) ∣ (ix p∈) (ix q∈)
        (λ e → p≢q (trans (sym (ix-lookup p∈)) (trans (cong (lookup pts) e) (ix-lookup q∈))))
        (inside-at (ix p∈) (ix-lookup p∈) (∈-part p∈ p-line))
        (inside-at (ix q∈) (ix-lookup q∈) (∈-part q∈ q-line)))

    side⁺ : 1 ≤ ∣ open⁺ᵐ (Vec.map sg pts) (maskOf pts Z) ∣
    side⁺ = subst (λ M → 1 ≤ ∣ M ∣) (maskOf-part pts ⊕ sg Z)
      (1≤∣ maskOf pts (open⁺ sg Z) ∣ (ix a∈) (inside-at (ix a∈) (ix-lookup a∈) (∈-part a∈ a⁺)))

    side⁻ : 1 ≤ ∣ open⁻ᵐ (Vec.map sg pts) (maskOf pts Z) ∣
    side⁻ = subst (λ M → 1 ≤ ∣ M ∣) (maskOf-part pts ⊖ sg Z)
      (1≤∣ maskOf pts (open⁻ sg Z) ∣ (ix b∈) (inside-at (ix b∈) (ix-lookup b∈) (∈-part b∈ b⁻)))

  -- The children of the mask cut are the masks of the children.
  Y⁺-mask : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) → Y⁺ᶜ (mask-cut c cov) ≡ maskOf pts (Y⁺ c)
  Y⁺-mask {Z} c cov = trans (cong (_∪ maskOf pts (PCut.E c)) (sym (maskOf-part pts ⊕ (PCut.sg c) Z)))
    (sym (maskOf-++ pts (open⁺ (PCut.sg c) Z) (PCut.E c)))

  Y⁻-mask : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) → Y⁻ᶜ (mask-cut c cov) ≡ maskOf pts (Y⁻ c)
  Y⁻-mask {Z} c cov = trans (cong (_∪ maskOf pts (PCut.E c)) (sym (maskOf-part pts ⊖ (PCut.sg c) Z)))
    (sym (maskOf-++ pts (open⁻ (PCut.sg c) Z) (PCut.E c)))

  -- Seam points have sign 0 at their sites.
  seam-sign : ∀ {Z} (c : PCut Z) (i : Fin N) → lookup (maskOf pts (PCut.E c)) i ≡ true →
    lookup (Vec.map (PCut.sg c) pts) i ≡ 0s
  seam-sign c i h = trans (V.lookup-map i (PCut.sg c) pts) (all-lookup (PCut.E-line c) (memSide-sound (trans (sym (lookup-maskOf pts (PCut.E c) i)) h)))
    where
    all-lookup : ∀ {P : Point → Set} {L x} → All P L → x ∈ˡ L → P x
    all-lookup (px ∷ _) (here refl) = px
    all-lookup (_ ∷ ps) (there m) = all-lookup ps m

  -- The tree homomorphism.
  flatten : ∀ {Z} (t : PTree Z) → Covers pts (sites t) → CutTree (maskOf pts Z)
  flatten {Z} (leaf _) cov = CT.leaf _
  flatten {Z} (node c l r) cov =
    CT.node (mask-cut c covZ)
      (subst CutTree (sym (Y⁺-mask c covZ)) (flatten l covL))
      (subst CutTree (sym (Y⁻-mask c covZ)) (flatten r covR))
    where
    covZ : Covers pts Z
    covZ m = cov (∈-++⁺ˡ m)
    covL : Covers pts (sites l)
    covL m = cov (∈-++⁺ʳ Z (∈-++⁺ˡ m))
    covR : Covers pts (sites r)
    covR m = cov (∈-++⁺ʳ Z (∈-++⁺ʳ (sites l) m))

------------------------------------------------------------------------
-- The universe of a tree: deduplicated sites, enumerated.

open import Arithmetic.PointUniverse using (_≟P_)

private
  inj-list : ∀ (U : List Point) → Unique U → ∀ (i j : Fin (length U)) → lookupˡ U i ≡ lookupˡ U j → i ≡ j
  inj-list (x ∷ U) (px ∷ pU) zero zero e = refl
  inj-list (x ∷ U) (px ∷ pU) zero (suc j) e = ⊥-elim (all-ne px j e)
    where
    all-ne : ∀ {x} {U : List Point} → All (λ y → x ≡ y → ⊥) U → ∀ j → x ≡ lookupˡ U j → ⊥
    all-ne (p ∷ _) zero = p
    all-ne (_ ∷ ps) (suc j) = all-ne ps j
  inj-list (x ∷ U) (px ∷ pU) (suc i) zero e = ⊥-elim (all-ne px i (sym e))
    where
    all-ne : ∀ {x} {U : List Point} → All (λ y → x ≡ y → ⊥) U → ∀ j → x ≡ lookupˡ U j → ⊥
    all-ne (p ∷ _) zero = p
    all-ne (_ ∷ ps) (suc j) = all-ne ps j
  inj-list (x ∷ U) (px ∷ pU) (suc i) (suc j) e = cong suc (inj-list U pU i j e)

  index-of : ∀ {U : List Point} {x} → x ∈ˡ U → ∃ λ (i : Fin (length U)) → lookupˡ U i ≡ x
  index-of (here refl) = zero , refl
  index-of (there m) with index-of m
  ... | i , e = suc i , e

module Universe {Z : List Point} (t : PTree Z) where
  U : List Point
  U = deduplicate _≟P_ (sites t)

  size : ℕ
  size = length U

  pts : Vec Point size
  pts = Vec.tabulate (lookupˡ U)

  pts-inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j
  pts-inj i j e = inj-list U (deduplicate-! _≟P_ (sites t)) i j
    (trans (sym (V.lookup∘tabulate (lookupˡ U) i)) (trans e (V.lookup∘tabulate (lookupˡ U) j)))

  -- Every point of every node is a site of the universe.
  covers : Covers pts (sites t)
  covers m with index-of (∈-deduplicate⁺ _≟P_ m)
  ... | i , e = i , trans (V.lookup∘tabulate (lookupˡ U) i) e

  -- The flattened tree and its root mask.
  module C = CT {size}

  flat : C.CutTree (maskOf pts Z)
  flat = flatten pts pts-inj t covers
