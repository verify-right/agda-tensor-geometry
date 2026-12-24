{-# OPTIONS --safe --without-K #-}
-- The width of a point list through a chain polygon, and the widths of pairs and triangles.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(b):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--   w({p, q}) = |pq|,    w({a, b, c}) = ½ (|ab| + |bc| + |ca|).
--
-- `chain-wL`: if the points of the two chains of a chain polygon Q (Arithmetic.HullPolygon.chain-polygon)
-- are the points of a list, then wL of the list is width Q (width-hull).
-- `pair-wL`: wL {p, q} = |q − p|, from Arithmetic.WidthMask.wMask-flat.
-- `triangle-wL⁺`, `triangle-wL⁻`: for s₀ <ˡ s₁ <ˡ s₂ with orient s₀ s₁ s₂ positive resp. negative,
--   wL {s₀, s₁, s₂} = ½ ⊙ (|s₁s₀| + |s₂s₁| + |s₀s₂|), with Q the triangle as a chain polygon.
-- `triangle-wL`: the same for every list a, b, c with orient a b c ≠ 0, in the cyclic form of `T`.
module Arithmetic.ListWidthChain where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.HullEdges as HE
open import Arithmetic.HullPolygon using (HullRep; hullPolygon; chain-polygon; walk⊆; walk⊇)
open import Arithmetic.HullPopNeg using (_>ˡ_)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.LexOrder using (_<ˡ_; <ˡ-trans)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.Orientation using (orient; orient-cyclic; orient-swap)
open import Arithmetic.PolygonHullWidth using (width-hull)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.ProjectionChain using (neg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; ∃; proj₁; proj₂)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

module Chain (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

  open OrderedAbelianGroup G renaming (Carrier to V)

  -- The width of the hull polygon of a nonempty list (Arithmetic.WidthMask.wList).
  wN : Point → List Point → V
  wN x xs = width G L S D ℓ isℓ (HullRep.poly (hullPolygon x xs))

  module _ (x : Point) (xs : List Point) (a : Point) (C : List Point) (m : Point) (E : List Point)
    (oa : AllPairs _<ˡ_ (a ∷ C)) (ca : HE.Convex (a ∷ C))
    (om : AllPairs _>ˡ_ (m ∷ E)) (cm : HE.Convex (m ∷ E))
    (bm : HE.bot a C ≡ m) (ba : HE.bot m E ≡ a)
    (cover : ∀ {z} → z ∈ (x ∷ xs) → z ∈ (a ∷ C) ⊎ z ∈ (m ∷ E))
    (sub₁ : ∀ {z} → z ∈ (a ∷ C) → z ∈ (x ∷ xs)) (sub₂ : ∀ {z} → z ∈ (m ∷ E) → z ∈ (x ∷ xs)) where

    -- The hull polygon and the chain polygon have the same width.
    chain-wL : wN x xs ≡ width G L S D ℓ isℓ (chain-polygon a C m E oa ca om cm bm ba)
    chain-wL = width-hull {HullRep.poly (hullPolygon x xs)} {HullRep.base (hullPolygon x xs)}
      {chain-polygon a C m E oa ca om cm bm ba} {a}
      (λ c → conv-idem (conv-mono (λ zm → gen (walk⊇ a C m E oa ca om cm bm ba (cover zm))) (HullRep.from (hullPolygon x xs) c)))
      (λ c → HullRep.to (hullPolygon x xs) (conv-idem (conv-mono (λ vm → gen (back (walk⊆ a C m E oa ca om cm bm ba vm))) c)))
      G L S D ℓ isℓ H
      where
      back : ∀ {z} → z ∈ (a ∷ C) ⊎ z ∈ (m ∷ E) → z ∈ (x ∷ xs)
      back (inj₁ h) = sub₁ h
      back (inj₂ h) = sub₂ h

  open import Arithmetic.PolygonPerimeter using (module Width)
  open Width G L S D using (W)
  open Scaling S using (_⊙_)

  -- The perimeter of the triangle x, y, z.
  T : Point → Point → Point → V
  T x y z = ℓ (diff y x) + (ℓ (diff z y) + (ℓ (diff x z) + 0#))

  private
    neg-diff : ∀ x y → neg (diff y x) ≡ diff x y
    neg-diff (x₁ , x₂) (y₁ , y₂) = cong₂ _,_ (l y₁ x₁) (l y₂ x₂)
      where
      l : ∀ a b → R.- (a R.- b) ≡ b R.- a
      l = solve-∀

  ℓ-sym : ∀ x y → ℓ (diff x y) ≡ ℓ (diff y x)
  ℓ-sym x y = LengthLaws.len-unique L (isℓ (diff x y))
    (subst (λ v → LengthLaws.IsLen L v (ℓ (diff y x))) (neg-diff x y) (LengthLaws.len-neg L (isℓ (diff y x))))

  private
    rev3 : ∀ u v w → w + (v + (u + 0#)) ≡ u + (v + (w + 0#))
    rev3 u v w = trans (cong (λ t → w + (v + t)) (+-identityʳ u))
      (trans (sym (+-assoc w v u)) (trans (+-comm (w + v) u)
        (trans (cong (u +_) (+-comm w v)) (cong (λ t → u + (v + t)) (sym (+-identityʳ w))))))

  module Tri (s₀ s₁ s₂ : Point) (o₀₁ : s₀ <ˡ s₁) (o₁₂ : s₁ <ˡ s₂) where
    private o₀₂ = <ˡ-trans o₀₁ o₁₂

    -- Counterclockwise: the lower chain s₀ s₁ s₂ and the upper chain s₂ s₀.
    triangle-wL⁺ : 0ℚ < orient s₀ s₁ s₂ → wN s₀ (s₁ ∷ s₂ ∷ []) ≡ W (T s₀ s₁ s₂)
    triangle-wL⁺ h = chain-wL s₀ (s₁ ∷ s₂ ∷ []) s₀ (s₁ ∷ s₂ ∷ []) s₂ (s₀ ∷ [])
      ((o₀₁ ∷ o₀₂ ∷ []) ∷ (o₁₂ ∷ []) ∷ [] ∷ []) (h , tt) ((o₀₂ ∷ []) ∷ [] ∷ []) tt refl refl
      (λ { (here refl) → inj₁ (here refl) ; (there (here refl)) → inj₁ (there (here refl))
         ; (there (there (here refl))) → inj₁ (there (there (here refl))) })
      (λ m → m)
      (λ { (here refl) → there (there (here refl)) ; (there (here refl)) → here refl })

    -- Clockwise: the lower chain s₀ s₂ and the upper chain s₂ s₁ s₀.
    triangle-wL⁻ : orient s₀ s₁ s₂ < 0ℚ → wN s₀ (s₁ ∷ s₂ ∷ []) ≡ W (T s₀ s₁ s₂)
    triangle-wL⁻ h = trans
      (chain-wL s₀ (s₁ ∷ s₂ ∷ []) s₀ (s₂ ∷ []) s₂ (s₁ ∷ s₀ ∷ [])
        ((o₀₂ ∷ []) ∷ [] ∷ []) tt ((o₁₂ ∷ o₀₂ ∷ []) ∷ (o₀₁ ∷ []) ∷ [] ∷ []) (pos , tt) refl refl
        (λ { (here refl) → inj₁ (here refl) ; (there (here refl)) → inj₂ (there (here refl))
           ; (there (there (here refl))) → inj₁ (there (here refl)) })
        (λ { (here refl) → here refl ; (there (here refl)) → there (there (here refl)) })
        (λ { (here refl) → there (there (here refl)) ; (there (here refl)) → there (here refl) ; (there (there (here refl))) → here refl }))
      (cong W (trans (cong₂ (λ p q → p + (q + (ℓ (diff s₀ s₁) + 0#))) (ℓ-sym s₂ s₀) (ℓ-sym s₁ s₂))
                 (trans (cong (λ t → ℓ (diff s₀ s₂) + (ℓ (diff s₂ s₁) + (t + 0#))) (ℓ-sym s₀ s₁))
                   (trans (rev3 (ℓ (diff s₁ s₀)) (ℓ (diff s₂ s₁)) (ℓ (diff s₀ s₂))) refl))))
      where
      pos : 0ℚ < orient s₂ s₁ s₀
      pos = subst (0ℚ <_) (sym (trans (orient-cyclic s₂ s₁ s₀) (orient-swap s₀ s₁ s₂))) (Q.neg-antimono-< h)
