{-# OPTIONS --safe --without-K #-}
-- The finite Crofton price of four sites whose cuts all have rank r.
--
-- Sites p, q, s, t in this cyclic order. The cycle has edges
-- e₁ = p − q, e₂ = q − s, e₃ = s − t, e₄ = p − t (earlier minus later, as in
-- Arithmetic.CroftonThreeSitePrice). On a sector (A , B) the sites sort as
-- v₁, v₂, v₃, v₄ by ⟨A+B,·⟩ (Arithmetic.CroftonOrder4). With x = wt (v₂−v₁),
-- y = wt (v₃−v₂), z = wt (v₄−v₃) the cut terms are x, y, z, and the width is
-- x ⊞ y ⊞ z (Arithmetic.CroftonEqualRankPrice.gap-sum). Each signed edge weight
-- signedW eᵢ is the weight of the gap between two sorted sites, which is one of
-- x, y, z, x⊞y, y⊞z, x⊞y⊞z. If the values ⟨A+B,·⟩ around the cycle do not alternate
-- (`Arithmetic.CroftonOrder4.Unimodal`), the four edge weights sum to twice the width:
--
--   (x⊞y⊞z) ⊞ (x⊞y⊞z) ≈ signedW e₁ ⊞ (signedW e₂ ⊞ (signedW e₃ ⊞ signedW e₄)).
--
-- This is checked in each of the 16 admissible orders by the commutative-monoid
-- solver (Arithmetic.CroftonFracMonoid). The 8 alternating orders are excluded
-- by the hypothesis.
--
-- Theorem `four-site-price`. Let p, q, s, t be sites with p≠q, q≠s, s≠t, p≠t, let
-- ℓ₁, ℓ₂, ℓ₃, ℓ₄ be the lengths of e₁, e₂, e₃, e₄, let all cuts of points of the
-- sites have rank r (`Arithmetic.CroftonEqualRankPrice.EqRank`), and let `Unimodal`
-- hold on every sector. Then
--
--   price rk (p ∷ q ∷ s ∷ t ∷ []) ≋ (r , half (fr ℓ₁ ⊞ (fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄)))) ∷ [],
--
-- that is, half of the perimeter of the cycle p q s t, times log₂ r.
--
-- Scope. The sum is the perimeter of the cycle p q s t. It is the perimeter of the
-- convex hull exactly when the four points are in convex position in this cyclic order.
-- For the unit square p,q,s,t in cyclic order, `Unimodal` holds in every direction;
-- for the crossed order p,s,q,t, or for a point inside the triangle of the other three,
-- it fails in a positive fraction of directions (examples/python/crofton_four_site.py).
-- Deriving `Unimodal` on the sectors from the coordinates is not formalized: it is a
-- hypothesis. The equality is of formal sums (Arithmetic.CroftonTwoSitePrice.≋), not an
-- evaluation of logarithms. That a tensor network has the ranks `EqRank` is an assumption.
module Arithmetic.CroftonFourSitePrice where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonFracMonoid as FM
import Arithmetic.CroftonOrder4 as O4
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (_⊟_; sectors; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot)
import Algebra.Solver.CommutativeMonoid as Sol
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK)
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}
    ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
    ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}
    quarter = CW.quarter K E
    open Sol (FM.fracCM K E) using (solve; _⊕_; _⊜_)

  -- the four edge weights, summed
  Q4 : Frac → Frac → Frac → Frac → Frac
  Q4 a b c d = a ⊞ (b ⊞ (c ⊞ d))

  assemble : ∀ {e₁ e₂ e₃ e₄ E₁ E₂ E₃ E₄ W S} → e₁ ≈ E₁ → e₂ ≈ E₂ → e₃ ≈ E₃ → e₄ ≈ E₄ →
    W ≈ S → S ⊞ S ≈ E₁ ⊞ (E₂ ⊞ (E₃ ⊞ E₄)) → W ⊞ W ≈ Q4 e₁ e₂ e₃ e₄
  assemble {e₁} {e₂} {e₃} {e₄} {E₁} {E₂} {E₃} {E₄} {W} {S} h₁ h₂ h₃ h₄ hw hs =
    ≈-trans {W ⊞ W} {S ⊞ S} {Q4 e₁ e₂ e₃ e₄} (⊞-cong {W} {S} {W} {S} hw hw)
      (≈-trans {S ⊞ S} {E₁ ⊞ (E₂ ⊞ (E₃ ⊞ E₄))} {Q4 e₁ e₂ e₃ e₄} hs
        (≈-sym {Q4 e₁ e₂ e₃ e₄} {E₁ ⊞ (E₂ ⊞ (E₃ ⊞ E₄))}
          (⊞-cong {e₁} {E₁} {e₂ ⊞ (e₃ ⊞ e₄)} {E₂ ⊞ (E₃ ⊞ E₄)} h₁
            (⊞-cong {e₂} {E₂} {e₃ ⊞ e₄} {E₃ ⊞ E₄} h₂ (⊞-cong {e₃} {E₃} {e₄} {E₄} h₃ h₄)))))

  merge : ∀ a b c d a′ b′ c′ d′ → Q4 a b c d ⊞ Q4 a′ b′ c′ d′ ≈ Q4 (a ⊞ a′) (b ⊞ b′) (c ⊞ c′) (d ⊞ d′)
  merge = solve 8 (λ a b c d a′ b′ c′ d′ →
    (a ⊕ (b ⊕ (c ⊕ d))) ⊕ (a′ ⊕ (b′ ⊕ (c′ ⊕ d′))) ⊜ (a ⊕ a′) ⊕ ((b ⊕ b′) ⊕ ((c ⊕ c′) ⊕ (d ⊕ d′)))) refl

  zero4 : fr 0# ≈ Q4 (fr 0#) (fr 0#) (fr 0#) (fr 0#)
  zero4 = ≈-sym {Q4 (fr 0#) (fr 0#) (fr 0#) (fr 0#)} {fr 0#}
    (≈-trans {fr 0# ⊞ (fr 0# ⊞ (fr 0# ⊞ fr 0#))} {fr 0# ⊞ (fr 0# ⊞ fr 0#)} {fr 0#}
      (⊞-congʳ {fr 0#} {fr 0# ⊞ (fr 0# ⊞ fr 0#)} {fr 0# ⊞ fr 0#} (⊞-congʳ {fr 0#} {fr 0# ⊞ fr 0#} {fr 0#} z))
      (≈-trans {fr 0# ⊞ (fr 0# ⊞ fr 0#)} {fr 0# ⊞ fr 0#} {fr 0#} (⊞-congʳ {fr 0#} {fr 0# ⊞ fr 0#} {fr 0#} z) z))
    where z : fr 0# ⊞ fr 0# ≈ fr 0#
          z = CS.⊞F-zeroʳ K E (fr 0#)

  quarter-Q4 : ∀ a b c d → quarter (Q4 a b c d) ≈ Q4 (quarter a) (quarter b) (quarter c) (quarter d)
  quarter-Q4 a b c d = ≈-sym {Q4 (quarter a) (quarter b) (quarter c) (quarter d)} {quarter (Q4 a b c d)}
    (≈-trans {quarter a ⊞ (quarter b ⊞ (quarter c ⊞ quarter d))} {quarter a ⊞ (quarter b ⊞ quarter (c ⊞ d))}
      {quarter (a ⊞ (b ⊞ (c ⊞ d)))}
      (⊞-congʳ {quarter a} {quarter b ⊞ (quarter c ⊞ quarter d)} {quarter b ⊞ quarter (c ⊞ d)}
        (⊞-congʳ {quarter b} {quarter c ⊞ quarter d} {quarter (c ⊞ d)} (TS.quarter-⊞ K E c d)))
      (≈-trans {quarter a ⊞ (quarter b ⊞ quarter (c ⊞ d))} {quarter a ⊞ quarter (b ⊞ (c ⊞ d))} {quarter (a ⊞ (b ⊞ (c ⊞ d)))}
        (⊞-congʳ {quarter a} {quarter b ⊞ quarter (c ⊞ d)} {quarter (b ⊞ (c ⊞ d))} (TS.quarter-⊞ K E b (c ⊞ d)))
        (TS.quarter-⊞ K E a (b ⊞ (c ⊞ d)))))

  -- The sum of the four edge weights is twice the width, in each admissible order.
  private
    L1 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x) ⊞ ((y) ⊞ ((z) ⊞ (x ⊞ (y ⊞ z))))
    L1 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x) ⊕ ((y) ⊕ ((z) ⊕ (x ⊕ (y ⊕ z))))) refl
    L2 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x) ⊞ ((y ⊞ z) ⊞ ((z) ⊞ (x ⊞ y)))
    L2 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x) ⊕ ((y ⊕ z) ⊕ ((z) ⊕ (x ⊕ y)))) refl
    L3 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x ⊞ y) ⊞ ((z) ⊞ ((y ⊞ z) ⊞ (x)))
    L3 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x ⊕ y) ⊕ ((z) ⊕ ((y ⊕ z) ⊕ (x)))) refl
    L4 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x ⊞ (y ⊞ z)) ⊞ ((z) ⊞ ((y) ⊞ (x)))
    L4 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x ⊕ (y ⊕ z)) ⊕ ((z) ⊕ ((y) ⊕ (x)))) refl
    L5 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x) ⊞ ((x ⊞ y) ⊞ ((z) ⊞ (y ⊞ z)))
    L5 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x) ⊕ ((x ⊕ y) ⊕ ((z) ⊕ (y ⊕ z)))) refl
    L6 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x) ⊞ ((x ⊞ (y ⊞ z)) ⊞ ((z) ⊞ (y)))
    L6 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x) ⊕ ((x ⊕ (y ⊕ z)) ⊕ ((z) ⊕ (y)))) refl
    L7 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x ⊞ y) ⊞ ((x) ⊞ ((y ⊞ z) ⊞ (z)))
    L7 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x ⊕ y) ⊕ ((x) ⊕ ((y ⊕ z) ⊕ (z)))) refl
    L8 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (x ⊞ (y ⊞ z)) ⊞ ((x) ⊞ ((y) ⊞ (z)))
    L8 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (x ⊕ (y ⊕ z)) ⊕ ((x) ⊕ ((y) ⊕ (z)))) refl
    L9 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (y) ⊞ ((x) ⊞ ((x ⊞ (y ⊞ z)) ⊞ (z)))
    L9 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (y) ⊕ ((x) ⊕ ((x ⊕ (y ⊕ z)) ⊕ (z)))) refl
    L10 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (y ⊞ z) ⊞ ((x) ⊞ ((x ⊞ y) ⊞ (z)))
    L10 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (y ⊕ z) ⊕ ((x) ⊕ ((x ⊕ y) ⊕ (z)))) refl
    L11 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (z) ⊞ ((x ⊞ (y ⊞ z)) ⊞ ((x) ⊞ (y)))
    L11 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (z) ⊕ ((x ⊕ (y ⊕ z)) ⊕ ((x) ⊕ (y)))) refl
    L12 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (z) ⊞ ((x ⊞ y) ⊞ ((x) ⊞ (y ⊞ z)))
    L12 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (z) ⊕ ((x ⊕ y) ⊕ ((x) ⊕ (y ⊕ z)))) refl
    L13 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (y) ⊞ ((z) ⊞ ((x ⊞ (y ⊞ z)) ⊞ (x)))
    L13 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (y) ⊕ ((z) ⊕ ((x ⊕ (y ⊕ z)) ⊕ (x)))) refl
    L14 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (y ⊞ z) ⊞ ((z) ⊞ ((x ⊞ y) ⊞ (x)))
    L14 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (y ⊕ z) ⊕ ((z) ⊕ ((x ⊕ y) ⊕ (x)))) refl
    L15 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (z) ⊞ ((y ⊞ z) ⊞ ((x) ⊞ (x ⊞ y)))
    L15 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (z) ⊕ ((y ⊕ z) ⊕ ((x) ⊕ (x ⊕ y)))) refl
    L16 : ∀ x y z → (x ⊞ (y ⊞ z)) ⊞ (x ⊞ (y ⊞ z)) ≈ (z) ⊞ ((y) ⊞ ((x) ⊞ (x ⊞ (y ⊞ z))))
    L16 = solve 3 (λ x y z → (x ⊕ (y ⊕ z)) ⊕ (x ⊕ (y ⊕ z)) ⊜ (z) ⊕ ((y) ⊕ ((x) ⊕ (x ⊕ (y ⊕ z))))) refl

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; signedW-pos; signedW-neg; sumW)
    open TS.WithTotal K E tl using (price)
    open CT.WithTotal K E tl using (wire-quarter)
    open ER.WithTotal K E tl using (split; Facts; equal-rank-price)

    -- the weight of the gap between two sorted sites, in terms of the consecutive gaps
    w12 : ∀ (A B a b c d : Vec) → wt (b ⊟ a) A B ≈ wt (b ⊟ a) A B
    w23 : ∀ (A B a b c d : Vec) → wt (c ⊟ b) A B ≈ wt (c ⊟ b) A B
    w34 : ∀ (A B a b c d : Vec) → wt (d ⊟ c) A B ≈ wt (d ⊟ c) A B
    w13 : ∀ (A B a b c d : Vec) → wt (c ⊟ a) A B ≈ wt (b ⊟ a) A B ⊞ wt (c ⊟ b) A B
    w24 : ∀ (A B a b c d : Vec) → wt (d ⊟ b) A B ≈ wt (c ⊟ b) A B ⊞ wt (d ⊟ c) A B
    w14 : ∀ (A B a b c d : Vec) → wt (d ⊟ a) A B ≈ wt (b ⊟ a) A B ⊞ (wt (c ⊟ b) A B ⊞ wt (d ⊟ c) A B)
    w12 A B a b c d = ≈-refl {wt (b ⊟ a) A B}
    w23 A B a b c d = ≈-refl {wt (c ⊟ b) A B}
    w34 A B a b c d = ≈-refl {wt (d ⊟ c) A B}
    w13 A B a b c d = split A B a b c
    w24 A B a b c d = split A B b c d
    w14 A B a b c d =
      ≈-trans {wt (d ⊟ a) A B} {wt (b ⊟ a) A B ⊞ wt (d ⊟ b) A B} {wt (b ⊟ a) A B ⊞ (wt (c ⊟ b) A B ⊞ wt (d ⊟ c) A B)}
        (split A B a b d)
        (⊞-congʳ {wt (b ⊟ a) A B} {wt (d ⊟ b) A B} {wt (c ⊟ b) A B ⊞ wt (d ⊟ c) A B} (split A B b c d))

    edge-up : ∀ A B u w {X} → ¬ (dot (A ⊞v B) u ≤ dot (A ⊞v B) w) → wt (u ⊟ w) A B ≈ X →
      signedW (u ⊟ w) (A , B) ≈ X
    edge-up A B u w {X} n h =
      subst (λ Y → Y ≈ X) (sym (signedW-pos (u ⊟ w) A B (TS.gap-pos (A ⊞v B) u w n))) h

    edge-dn : ∀ A B u w {X} → dot (A ⊞v B) u ≤ dot (A ⊞v B) w → wt (w ⊟ u) A B ≈ X →
      signedW (u ⊟ w) (A , B) ≈ X
    edge-dn A B u w {X} le h =
      subst (λ Y → Y ≈ X)
        (sym (trans (signedW-neg (u ⊟ w) A B (TS.gap-nonpos (A ⊞v B) u w le))
                    (cong (λ d → wt d A B) (sym (TS.⊟-flip u w)))))
        h

    module Sector (rk : List Point → ℕ) (p q s t : Point) (r : ℕ) where
      sites : List Point
      sites = p ∷ q ∷ s ∷ t ∷ []

      P : Point → Set
      P x = x ∈ sites

      ∈p : p ∈ sites
      ∈p = here refl
      ∈q : q ∈ sites
      ∈q = there (here refl)
      ∈s : s ∈ sites
      ∈s = there (there (here refl))
      ∈t : t ∈ sites
      ∈t = there (there (there (here refl)))

      G : Vec × Vec → Frac
      G sec = Q4 (signedW (p ⊟ q) sec) (signedW (q ⊟ s) sec) (signedW (s ⊟ t) sec) (signedW (p ⊟ t) sec)

      -- On a sector without alternation, the width doubled is the sum of the edge weights.
      facts : ∀ A B → O4.Unimodal (A ⊞v B) p q s t → Facts P G A B (orderOn (A ⊞v B) sites)
      facts A B U = go (O4.order4 (A ⊞v B) p q s t)
        where
        go : ∀ {L} → O4.Order4 (A ⊞v B) p q s t L → Facts P G A B L
        go (O4.o-pqst ab bc cd ad) = p , q , s ∷ t ∷ [] , refl ,
          (∈p ∷ ∈q ∷ ∈s ∷ ∈t ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (q ⊟ p) A B} {E₂ = wt (s ⊟ q) A B} {E₃ = wt (t ⊟ s) A B} {E₄ = (wt (q ⊟ p) A B ⊞ (wt (s ⊟ q) A B ⊞ wt (t ⊟ s) A B))} {W = wt (t ⊟ p) A B} {S = wt (q ⊟ p) A B ⊞ (wt (s ⊟ q) A B ⊞ wt (t ⊟ s) A B)}
            (edge-dn A B p q {X = wt (q ⊟ p) A B} ab (w12 A B p q s t)) (edge-dn A B q s {X = wt (s ⊟ q) A B} bc (w23 A B p q s t)) (edge-dn A B s t {X = wt (t ⊟ s) A B} cd (w34 A B p q s t)) (edge-dn A B p t {X = (wt (q ⊟ p) A B ⊞ (wt (s ⊟ q) A B ⊞ wt (t ⊟ s) A B))} ad (w14 A B p q s t))
            (w14 A B p q s t) (L1 (wt (q ⊟ p) A B) (wt (s ⊟ q) A B) (wt (t ⊟ s) A B))
        go (O4.o-pqts ab bc cd ad) = p , q , t ∷ s ∷ [] , refl ,
          (∈p ∷ ∈q ∷ ∈t ∷ ∈s ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (q ⊟ p) A B} {E₂ = (wt (t ⊟ q) A B ⊞ wt (s ⊟ t) A B)} {E₃ = wt (s ⊟ t) A B} {E₄ = (wt (q ⊟ p) A B ⊞ wt (t ⊟ q) A B)} {W = wt (s ⊟ p) A B} {S = wt (q ⊟ p) A B ⊞ (wt (t ⊟ q) A B ⊞ wt (s ⊟ t) A B)}
            (edge-dn A B p q {X = wt (q ⊟ p) A B} ab (w12 A B p q t s)) (edge-dn A B q s {X = (wt (t ⊟ q) A B ⊞ wt (s ⊟ t) A B)} bc (w24 A B p q t s)) (edge-up A B s t {X = wt (s ⊟ t) A B} cd (w34 A B p q t s)) (edge-dn A B p t {X = (wt (q ⊟ p) A B ⊞ wt (t ⊟ q) A B)} ad (w13 A B p q t s))
            (w14 A B p q t s) (L2 (wt (q ⊟ p) A B) (wt (t ⊟ q) A B) (wt (s ⊟ t) A B))
        go (O4.o-psqt ab bc cd ad) = ⊥-elim (proj₁ U ab bc cd ad)
        go (O4.o-pstq ab bc cd ad) = ⊥-elim (proj₁ U ab bc cd ad)
        go (O4.o-ptqs ab bc cd ad) = p , t , q ∷ s ∷ [] , refl ,
          (∈p ∷ ∈t ∷ ∈q ∷ ∈s ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = (wt (t ⊟ p) A B ⊞ wt (q ⊟ t) A B)} {E₂ = wt (s ⊟ q) A B} {E₃ = (wt (q ⊟ t) A B ⊞ wt (s ⊟ q) A B)} {E₄ = wt (t ⊟ p) A B} {W = wt (s ⊟ p) A B} {S = wt (t ⊟ p) A B ⊞ (wt (q ⊟ t) A B ⊞ wt (s ⊟ q) A B)}
            (edge-dn A B p q {X = (wt (t ⊟ p) A B ⊞ wt (q ⊟ t) A B)} ab (w13 A B p t q s)) (edge-dn A B q s {X = wt (s ⊟ q) A B} bc (w34 A B p t q s)) (edge-up A B s t {X = (wt (q ⊟ t) A B ⊞ wt (s ⊟ q) A B)} cd (w24 A B p t q s)) (edge-dn A B p t {X = wt (t ⊟ p) A B} ad (w12 A B p t q s))
            (w14 A B p t q s) (L3 (wt (t ⊟ p) A B) (wt (q ⊟ t) A B) (wt (s ⊟ q) A B))
        go (O4.o-ptsq ab bc cd ad) = p , t , s ∷ q ∷ [] , refl ,
          (∈p ∷ ∈t ∷ ∈s ∷ ∈q ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = (wt (t ⊟ p) A B ⊞ (wt (s ⊟ t) A B ⊞ wt (q ⊟ s) A B))} {E₂ = wt (q ⊟ s) A B} {E₃ = wt (s ⊟ t) A B} {E₄ = wt (t ⊟ p) A B} {W = wt (q ⊟ p) A B} {S = wt (t ⊟ p) A B ⊞ (wt (s ⊟ t) A B ⊞ wt (q ⊟ s) A B)}
            (edge-dn A B p q {X = (wt (t ⊟ p) A B ⊞ (wt (s ⊟ t) A B ⊞ wt (q ⊟ s) A B))} ab (w14 A B p t s q)) (edge-up A B q s {X = wt (q ⊟ s) A B} bc (w34 A B p t s q)) (edge-up A B s t {X = wt (s ⊟ t) A B} cd (w23 A B p t s q)) (edge-dn A B p t {X = wt (t ⊟ p) A B} ad (w12 A B p t s q))
            (w14 A B p t s q) (L4 (wt (t ⊟ p) A B) (wt (s ⊟ t) A B) (wt (q ⊟ s) A B))
        go (O4.o-qpst ab bc cd ad) = q , p , s ∷ t ∷ [] , refl ,
          (∈q ∷ ∈p ∷ ∈s ∷ ∈t ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (p ⊟ q) A B} {E₂ = (wt (p ⊟ q) A B ⊞ wt (s ⊟ p) A B)} {E₃ = wt (t ⊟ s) A B} {E₄ = (wt (s ⊟ p) A B ⊞ wt (t ⊟ s) A B)} {W = wt (t ⊟ q) A B} {S = wt (p ⊟ q) A B ⊞ (wt (s ⊟ p) A B ⊞ wt (t ⊟ s) A B)}
            (edge-up A B p q {X = wt (p ⊟ q) A B} ab (w12 A B q p s t)) (edge-dn A B q s {X = (wt (p ⊟ q) A B ⊞ wt (s ⊟ p) A B)} bc (w13 A B q p s t)) (edge-dn A B s t {X = wt (t ⊟ s) A B} cd (w34 A B q p s t)) (edge-dn A B p t {X = (wt (s ⊟ p) A B ⊞ wt (t ⊟ s) A B)} ad (w24 A B q p s t))
            (w14 A B q p s t) (L5 (wt (p ⊟ q) A B) (wt (s ⊟ p) A B) (wt (t ⊟ s) A B))
        go (O4.o-qpts ab bc cd ad) = q , p , t ∷ s ∷ [] , refl ,
          (∈q ∷ ∈p ∷ ∈t ∷ ∈s ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (p ⊟ q) A B} {E₂ = (wt (p ⊟ q) A B ⊞ (wt (t ⊟ p) A B ⊞ wt (s ⊟ t) A B))} {E₃ = wt (s ⊟ t) A B} {E₄ = wt (t ⊟ p) A B} {W = wt (s ⊟ q) A B} {S = wt (p ⊟ q) A B ⊞ (wt (t ⊟ p) A B ⊞ wt (s ⊟ t) A B)}
            (edge-up A B p q {X = wt (p ⊟ q) A B} ab (w12 A B q p t s)) (edge-dn A B q s {X = (wt (p ⊟ q) A B ⊞ (wt (t ⊟ p) A B ⊞ wt (s ⊟ t) A B))} bc (w14 A B q p t s)) (edge-up A B s t {X = wt (s ⊟ t) A B} cd (w34 A B q p t s)) (edge-dn A B p t {X = wt (t ⊟ p) A B} ad (w23 A B q p t s))
            (w14 A B q p t s) (L6 (wt (p ⊟ q) A B) (wt (t ⊟ p) A B) (wt (s ⊟ t) A B))
        go (O4.o-qspt ab bc cd ad) = q , s , p ∷ t ∷ [] , refl ,
          (∈q ∷ ∈s ∷ ∈p ∷ ∈t ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = (wt (s ⊟ q) A B ⊞ wt (p ⊟ s) A B)} {E₂ = wt (s ⊟ q) A B} {E₃ = (wt (p ⊟ s) A B ⊞ wt (t ⊟ p) A B)} {E₄ = wt (t ⊟ p) A B} {W = wt (t ⊟ q) A B} {S = wt (s ⊟ q) A B ⊞ (wt (p ⊟ s) A B ⊞ wt (t ⊟ p) A B)}
            (edge-up A B p q {X = (wt (s ⊟ q) A B ⊞ wt (p ⊟ s) A B)} ab (w13 A B q s p t)) (edge-dn A B q s {X = wt (s ⊟ q) A B} bc (w12 A B q s p t)) (edge-dn A B s t {X = (wt (p ⊟ s) A B ⊞ wt (t ⊟ p) A B)} cd (w24 A B q s p t)) (edge-dn A B p t {X = wt (t ⊟ p) A B} ad (w34 A B q s p t))
            (w14 A B q s p t) (L7 (wt (s ⊟ q) A B) (wt (p ⊟ s) A B) (wt (t ⊟ p) A B))
        go (O4.o-qstp ab bc cd ad) = q , s , t ∷ p ∷ [] , refl ,
          (∈q ∷ ∈s ∷ ∈t ∷ ∈p ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = (wt (s ⊟ q) A B ⊞ (wt (t ⊟ s) A B ⊞ wt (p ⊟ t) A B))} {E₂ = wt (s ⊟ q) A B} {E₃ = wt (t ⊟ s) A B} {E₄ = wt (p ⊟ t) A B} {W = wt (p ⊟ q) A B} {S = wt (s ⊟ q) A B ⊞ (wt (t ⊟ s) A B ⊞ wt (p ⊟ t) A B)}
            (edge-up A B p q {X = (wt (s ⊟ q) A B ⊞ (wt (t ⊟ s) A B ⊞ wt (p ⊟ t) A B))} ab (w14 A B q s t p)) (edge-dn A B q s {X = wt (s ⊟ q) A B} bc (w12 A B q s t p)) (edge-dn A B s t {X = wt (t ⊟ s) A B} cd (w23 A B q s t p)) (edge-up A B p t {X = wt (p ⊟ t) A B} ad (w34 A B q s t p))
            (w14 A B q s t p) (L8 (wt (s ⊟ q) A B) (wt (t ⊟ s) A B) (wt (p ⊟ t) A B))
        go (O4.o-qtps ab bc cd ad) = ⊥-elim (proj₂ U ab bc cd ad)
        go (O4.o-qtsp ab bc cd ad) = ⊥-elim (proj₂ U ab bc cd ad)
        go (O4.o-spqt ab bc cd ad) = ⊥-elim (proj₁ U ab bc cd ad)
        go (O4.o-sptq ab bc cd ad) = ⊥-elim (proj₁ U ab bc cd ad)
        go (O4.o-sqpt ab bc cd ad) = s , q , p ∷ t ∷ [] , refl ,
          (∈s ∷ ∈q ∷ ∈p ∷ ∈t ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (p ⊟ q) A B} {E₂ = wt (q ⊟ s) A B} {E₃ = (wt (q ⊟ s) A B ⊞ (wt (p ⊟ q) A B ⊞ wt (t ⊟ p) A B))} {E₄ = wt (t ⊟ p) A B} {W = wt (t ⊟ s) A B} {S = wt (q ⊟ s) A B ⊞ (wt (p ⊟ q) A B ⊞ wt (t ⊟ p) A B)}
            (edge-up A B p q {X = wt (p ⊟ q) A B} ab (w23 A B s q p t)) (edge-up A B q s {X = wt (q ⊟ s) A B} bc (w12 A B s q p t)) (edge-dn A B s t {X = (wt (q ⊟ s) A B ⊞ (wt (p ⊟ q) A B ⊞ wt (t ⊟ p) A B))} cd (w14 A B s q p t)) (edge-dn A B p t {X = wt (t ⊟ p) A B} ad (w34 A B s q p t))
            (w14 A B s q p t) (L9 (wt (q ⊟ s) A B) (wt (p ⊟ q) A B) (wt (t ⊟ p) A B))
        go (O4.o-sqtp ab bc cd ad) = s , q , t ∷ p ∷ [] , refl ,
          (∈s ∷ ∈q ∷ ∈t ∷ ∈p ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = (wt (t ⊟ q) A B ⊞ wt (p ⊟ t) A B)} {E₂ = wt (q ⊟ s) A B} {E₃ = (wt (q ⊟ s) A B ⊞ wt (t ⊟ q) A B)} {E₄ = wt (p ⊟ t) A B} {W = wt (p ⊟ s) A B} {S = wt (q ⊟ s) A B ⊞ (wt (t ⊟ q) A B ⊞ wt (p ⊟ t) A B)}
            (edge-up A B p q {X = (wt (t ⊟ q) A B ⊞ wt (p ⊟ t) A B)} ab (w24 A B s q t p)) (edge-up A B q s {X = wt (q ⊟ s) A B} bc (w12 A B s q t p)) (edge-dn A B s t {X = (wt (q ⊟ s) A B ⊞ wt (t ⊟ q) A B)} cd (w13 A B s q t p)) (edge-up A B p t {X = wt (p ⊟ t) A B} ad (w34 A B s q t p))
            (w14 A B s q t p) (L10 (wt (q ⊟ s) A B) (wt (t ⊟ q) A B) (wt (p ⊟ t) A B))
        go (O4.o-stpq ab bc cd ad) = s , t , p ∷ q ∷ [] , refl ,
          (∈s ∷ ∈t ∷ ∈p ∷ ∈q ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (q ⊟ p) A B} {E₂ = (wt (t ⊟ s) A B ⊞ (wt (p ⊟ t) A B ⊞ wt (q ⊟ p) A B))} {E₃ = wt (t ⊟ s) A B} {E₄ = wt (p ⊟ t) A B} {W = wt (q ⊟ s) A B} {S = wt (t ⊟ s) A B ⊞ (wt (p ⊟ t) A B ⊞ wt (q ⊟ p) A B)}
            (edge-dn A B p q {X = wt (q ⊟ p) A B} ab (w34 A B s t p q)) (edge-up A B q s {X = (wt (t ⊟ s) A B ⊞ (wt (p ⊟ t) A B ⊞ wt (q ⊟ p) A B))} bc (w14 A B s t p q)) (edge-dn A B s t {X = wt (t ⊟ s) A B} cd (w12 A B s t p q)) (edge-up A B p t {X = wt (p ⊟ t) A B} ad (w23 A B s t p q))
            (w14 A B s t p q) (L11 (wt (t ⊟ s) A B) (wt (p ⊟ t) A B) (wt (q ⊟ p) A B))
        go (O4.o-stqp ab bc cd ad) = s , t , q ∷ p ∷ [] , refl ,
          (∈s ∷ ∈t ∷ ∈q ∷ ∈p ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (p ⊟ q) A B} {E₂ = (wt (t ⊟ s) A B ⊞ wt (q ⊟ t) A B)} {E₃ = wt (t ⊟ s) A B} {E₄ = (wt (q ⊟ t) A B ⊞ wt (p ⊟ q) A B)} {W = wt (p ⊟ s) A B} {S = wt (t ⊟ s) A B ⊞ (wt (q ⊟ t) A B ⊞ wt (p ⊟ q) A B)}
            (edge-up A B p q {X = wt (p ⊟ q) A B} ab (w34 A B s t q p)) (edge-up A B q s {X = (wt (t ⊟ s) A B ⊞ wt (q ⊟ t) A B)} bc (w13 A B s t q p)) (edge-dn A B s t {X = wt (t ⊟ s) A B} cd (w12 A B s t q p)) (edge-up A B p t {X = (wt (q ⊟ t) A B ⊞ wt (p ⊟ q) A B)} ad (w24 A B s t q p))
            (w14 A B s t q p) (L12 (wt (t ⊟ s) A B) (wt (q ⊟ t) A B) (wt (p ⊟ q) A B))
        go (O4.o-tpqs ab bc cd ad) = t , p , q ∷ s ∷ [] , refl ,
          (∈t ∷ ∈p ∷ ∈q ∷ ∈s ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (q ⊟ p) A B} {E₂ = wt (s ⊟ q) A B} {E₃ = (wt (p ⊟ t) A B ⊞ (wt (q ⊟ p) A B ⊞ wt (s ⊟ q) A B))} {E₄ = wt (p ⊟ t) A B} {W = wt (s ⊟ t) A B} {S = wt (p ⊟ t) A B ⊞ (wt (q ⊟ p) A B ⊞ wt (s ⊟ q) A B)}
            (edge-dn A B p q {X = wt (q ⊟ p) A B} ab (w23 A B t p q s)) (edge-dn A B q s {X = wt (s ⊟ q) A B} bc (w34 A B t p q s)) (edge-up A B s t {X = (wt (p ⊟ t) A B ⊞ (wt (q ⊟ p) A B ⊞ wt (s ⊟ q) A B))} cd (w14 A B t p q s)) (edge-up A B p t {X = wt (p ⊟ t) A B} ad (w12 A B t p q s))
            (w14 A B t p q s) (L13 (wt (p ⊟ t) A B) (wt (q ⊟ p) A B) (wt (s ⊟ q) A B))
        go (O4.o-tpsq ab bc cd ad) = t , p , s ∷ q ∷ [] , refl ,
          (∈t ∷ ∈p ∷ ∈s ∷ ∈q ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = (wt (s ⊟ p) A B ⊞ wt (q ⊟ s) A B)} {E₂ = wt (q ⊟ s) A B} {E₃ = (wt (p ⊟ t) A B ⊞ wt (s ⊟ p) A B)} {E₄ = wt (p ⊟ t) A B} {W = wt (q ⊟ t) A B} {S = wt (p ⊟ t) A B ⊞ (wt (s ⊟ p) A B ⊞ wt (q ⊟ s) A B)}
            (edge-dn A B p q {X = (wt (s ⊟ p) A B ⊞ wt (q ⊟ s) A B)} ab (w24 A B t p s q)) (edge-up A B q s {X = wt (q ⊟ s) A B} bc (w34 A B t p s q)) (edge-up A B s t {X = (wt (p ⊟ t) A B ⊞ wt (s ⊟ p) A B)} cd (w13 A B t p s q)) (edge-up A B p t {X = wt (p ⊟ t) A B} ad (w12 A B t p s q))
            (w14 A B t p s q) (L14 (wt (p ⊟ t) A B) (wt (s ⊟ p) A B) (wt (q ⊟ s) A B))
        go (O4.o-tqps ab bc cd ad) = ⊥-elim (proj₂ U ab bc cd ad)
        go (O4.o-tqsp ab bc cd ad) = ⊥-elim (proj₂ U ab bc cd ad)
        go (O4.o-tspq ab bc cd ad) = t , s , p ∷ q ∷ [] , refl ,
          (∈t ∷ ∈s ∷ ∈p ∷ ∈q ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (q ⊟ p) A B} {E₂ = (wt (p ⊟ s) A B ⊞ wt (q ⊟ p) A B)} {E₃ = wt (s ⊟ t) A B} {E₄ = (wt (s ⊟ t) A B ⊞ wt (p ⊟ s) A B)} {W = wt (q ⊟ t) A B} {S = wt (s ⊟ t) A B ⊞ (wt (p ⊟ s) A B ⊞ wt (q ⊟ p) A B)}
            (edge-dn A B p q {X = wt (q ⊟ p) A B} ab (w34 A B t s p q)) (edge-up A B q s {X = (wt (p ⊟ s) A B ⊞ wt (q ⊟ p) A B)} bc (w24 A B t s p q)) (edge-up A B s t {X = wt (s ⊟ t) A B} cd (w12 A B t s p q)) (edge-up A B p t {X = (wt (s ⊟ t) A B ⊞ wt (p ⊟ s) A B)} ad (w13 A B t s p q))
            (w14 A B t s p q) (L15 (wt (s ⊟ t) A B) (wt (p ⊟ s) A B) (wt (q ⊟ p) A B))
        go (O4.o-tsqp ab bc cd ad) = t , s , q ∷ p ∷ [] , refl ,
          (∈t ∷ ∈s ∷ ∈q ∷ ∈p ∷ []) ,
          assemble {e₁ = signedW (p ⊟ q) (A , B)} {e₂ = signedW (q ⊟ s) (A , B)} {e₃ = signedW (s ⊟ t) (A , B)} {e₄ = signedW (p ⊟ t) (A , B)} {E₁ = wt (p ⊟ q) A B} {E₂ = wt (q ⊟ s) A B} {E₃ = wt (s ⊟ t) A B} {E₄ = (wt (s ⊟ t) A B ⊞ (wt (q ⊟ s) A B ⊞ wt (p ⊟ q) A B))} {W = wt (p ⊟ t) A B} {S = wt (s ⊟ t) A B ⊞ (wt (q ⊟ s) A B ⊞ wt (p ⊟ q) A B)}
            (edge-up A B p q {X = wt (p ⊟ q) A B} ab (w34 A B t s q p)) (edge-up A B q s {X = wt (q ⊟ s) A B} bc (w23 A B t s q p)) (edge-up A B s t {X = wt (s ⊟ t) A B} cd (w12 A B t s q p)) (edge-up A B p t {X = (wt (s ⊟ t) A B ⊞ (wt (q ⊟ s) A B ⊞ wt (p ⊟ q) A B))} ad (w14 A B t s q p))
            (w14 A B t s q p) (L16 (wt (s ⊟ t) A B) (wt (q ⊟ s) A B) (wt (p ⊟ q) A B))

      sums : ∀ ps → ER.sumOver K E G ps ≈ Q4 (sumW (p ⊟ q) ps) (sumW (q ⊟ s) ps) (sumW (s ⊟ t) ps) (sumW (p ⊟ t) ps)
      sums []       = zero4
      sums (u ∷ ps) =
        ≈-trans {G u ⊞ ER.sumOver K E G ps} {G u ⊞ Q4 (sumW (p ⊟ q) ps) (sumW (q ⊟ s) ps) (sumW (s ⊟ t) ps) (sumW (p ⊟ t) ps)}
          {Q4 (sumW (p ⊟ q) (u ∷ ps)) (sumW (q ⊟ s) (u ∷ ps)) (sumW (s ⊟ t) (u ∷ ps)) (sumW (p ⊟ t) (u ∷ ps))}
          (⊞-congʳ {G u} {ER.sumOver K E G ps} {Q4 (sumW (p ⊟ q) ps) (sumW (q ⊟ s) ps) (sumW (s ⊟ t) ps) (sumW (p ⊟ t) ps)} (sums ps))
          (merge (signedW (p ⊟ q) u) (signedW (q ⊟ s) u) (signedW (s ⊟ t) u) (signedW (p ⊟ t) u)
            (sumW (p ⊟ q) ps) (sumW (q ⊟ s) ps) (sumW (s ⊟ t) ps) (sumW (p ⊟ t) ps))

      -- Theorem. Four distinct sites in cyclic order, all cut ranks r, no alternation on the sectors.
      four-site-price : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄} → ER.EqRank rk r P →
        All (λ sec → O4.Unimodal (proj₁ sec ⊞v proj₂ sec) p q s t) (sectors sites) →
        p ≢ q → q ≢ s → s ≢ t → p ≢ t →
        IsLenK (p ⊟ q) ℓ₁ → IsLenK (q ⊟ s) ℓ₂ → IsLenK (s ⊟ t) ℓ₃ → IsLenK (p ⊟ t) ℓ₄ →
        TS._≋_ K E (price rk sites) ((r , T3.half K E (fr ℓ₁ ⊞ (fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄)))) ∷ [])
      four-site-price {ℓ₁} {ℓ₂} {ℓ₃} {ℓ₄} R uni p≢q q≢s s≢t p≢t l₁ l₂ l₃ l₄ =
        equal-rank-price rk r P sites G (fr ℓ₁ ⊞ (fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄))) R
          (All.map (λ {sec} U → facts (proj₁ sec) (proj₂ sec) U) uni) qW
        where
        secs = sectors sites
        w₁ : quarter (sumW (p ⊟ q) secs) ≈ fr ℓ₁
        w₁ = wire-quarter sites {p ⊟ q} {ℓ₁} (here refl) (λ z → p≢q (TS.⊟-zero p q z)) l₁
        w₂ : quarter (sumW (q ⊟ s) secs) ≈ fr ℓ₂
        w₂ = wire-quarter sites {q ⊟ s} {ℓ₂} (there (there (there (here refl)))) (λ z → q≢s (TS.⊟-zero q s z)) l₂
        w₃ : quarter (sumW (s ⊟ t) secs) ≈ fr ℓ₃
        w₃ = wire-quarter sites {s ⊟ t} {ℓ₃} (there (there (there (there (there (here refl)))))) (λ z → s≢t (TS.⊟-zero s t z)) l₃
        w₄ : quarter (sumW (p ⊟ t) secs) ≈ fr ℓ₄
        w₄ = wire-quarter sites {p ⊟ t} {ℓ₄} (there (there (here refl))) (λ z → p≢t (TS.⊟-zero p t z)) l₄
        qW : quarter (ER.sumOver K E G secs) ≈ fr ℓ₁ ⊞ (fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄))
        qW = ≈-trans {quarter (ER.sumOver K E G secs)}
          {quarter (Q4 (sumW (p ⊟ q) secs) (sumW (q ⊟ s) secs) (sumW (s ⊟ t) secs) (sumW (p ⊟ t) secs))}
          {fr ℓ₁ ⊞ (fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄))}
          (CW.quarter-cong K E {ER.sumOver K E G secs} {Q4 (sumW (p ⊟ q) secs) (sumW (q ⊟ s) secs) (sumW (s ⊟ t) secs) (sumW (p ⊟ t) secs)} (sums secs))
          (≈-trans {quarter (Q4 (sumW (p ⊟ q) secs) (sumW (q ⊟ s) secs) (sumW (s ⊟ t) secs) (sumW (p ⊟ t) secs))}
            {Q4 (quarter (sumW (p ⊟ q) secs)) (quarter (sumW (q ⊟ s) secs)) (quarter (sumW (s ⊟ t) secs)) (quarter (sumW (p ⊟ t) secs))}
            {fr ℓ₁ ⊞ (fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄))}
            (quarter-Q4 (sumW (p ⊟ q) secs) (sumW (q ⊟ s) secs) (sumW (s ⊟ t) secs) (sumW (p ⊟ t) secs))
            (⊞-cong {quarter (sumW (p ⊟ q) secs)} {fr ℓ₁} {quarter (sumW (q ⊟ s) secs) ⊞ (quarter (sumW (s ⊟ t) secs) ⊞ quarter (sumW (p ⊟ t) secs))} {fr ℓ₂ ⊞ (fr ℓ₃ ⊞ fr ℓ₄)} w₁
              (⊞-cong {quarter (sumW (q ⊟ s) secs)} {fr ℓ₂} {quarter (sumW (s ⊟ t) secs) ⊞ quarter (sumW (p ⊟ t) secs)} {fr ℓ₃ ⊞ fr ℓ₄} w₂
                (⊞-cong {quarter (sumW (s ⊟ t) secs)} {fr ℓ₃} {quarter (sumW (p ⊟ t) secs)} {fr ℓ₄} w₃ w₄))))
