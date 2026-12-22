{-# OPTIONS --safe --without-K #-}
-- Projected pieces of a convex set cut by a line.
--
-- Eto, The Integers We Thought We Knew, Theorem A.6(c) ("Cuts") and
-- Corollary A.4(c): https://hexagonmath.org/pdf/2612.04265v1#page=44
-- This is a constructive counterpart over ℚ², stated for any set H of
-- points closed under convex combination (`Convex`).
--
-- Let π be an affine form (the projection) and f an affine form (the
-- cut line f = 0). The two pieces of H are H ∩ {f ≥ 0} and H ∩ {f ≤ 0}.
--
--   cover    every value of π on H is a value of π on a piece;
--   crossing two points of H in opposite closed halves with equal π-value
--            have a point of H on the line with that same π-value;
--   overlap  (seam-overlap, seam-upper, seam-lower) a value of π is attained on both pieces exactly when it is
--            attained on H ∩ {f = 0}, the seam.
--
-- The crossing point is Arithmetic.CutIntersection.Cut.cut when both
-- points lie strictly off the line. When one lies on the line it is
-- itself the crossing; this covers a segment contained in the line.
-- No bound on H, no finiteness and no decidability beyond the order of ℚ
-- is used.
module Arithmetic.CutGeometry where

open import Arithmetic.ConvexSplit using (Split; Point)
open import Arithmetic.ProjectionBlend using (AffineForm; module Projection)
open import Arithmetic.CutIntersection using (module Cut)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

open import Arithmetic.ConvexSplit using (module Blend) public

-- A set of points closed under convex combination.
Convex : (Point → Set) → Set
Convex H = ∀ {a b} (s : Split a b) {p q} → H p → H q → H (Blend.mix s p q)

-- The convex hull of a set of generators, as an inductive predicate.
data Hull (V : Point → Set) : Point → Set where
  gen : ∀ {p} → V p → Hull V p
  mix : ∀ {a b} (s : Split a b) {p q} → Hull V p → Hull V q → Hull V (Blend.mix s p q)

hull-convex : ∀ {V} → Convex (Hull V)
hull-convex = mix

-- Values of an affine form on a set, on its closed halves, and on its seam.
Values : AffineForm → (Point → Set) → ℚ → Set
Values g H t = ∃ λ x → H x × AffineForm.eval g x ≡ t

Upper Lower Seam : AffineForm → (Point → Set) → Point → Set
Upper f H x = H x × 0ℚ ≤ AffineForm.eval f x
Lower f H x = H x × AffineForm.eval f x ≤ 0ℚ
Seam  f H x = H x × AffineForm.eval f x ≡ 0ℚ

-- An affine form takes the same value t at every blend of two points
-- where it takes the value t.
constant-on-segment : ∀ g {a b} (s : Split a b) {p q t} →
  AffineForm.eval g p ≡ t → AffineForm.eval g q ≡ t →
  AffineForm.eval g (Blend.mix s p q) ≡ t
constant-on-segment g s {p} {q} {t} gp gq =
  trans (commute p q)
    (trans (cong₂' gp gq) (trans (sym (Q.*-distribʳ-+ t u v))
      (trans (cong (_* t) unit) (Q.*-identityˡ t))))
  where
  open Split s
  open Projection s g using (commute)
  cong₂' : ∀ {x y} → x ≡ t → y ≡ t → u * x + v * y ≡ u * t + v * t
  cong₂' refl refl = refl

module _ (π f : AffineForm) {H : Point → Set} (conv : Convex H) where
  private
    eπ = AffineForm.eval π
    ef = AffineForm.eval f

  -- Crossing: opposite closed halves and equal projection give a point of
  -- the seam with that projection.
  crossing : ∀ {p q} → H p → H q → 0ℚ ≤ ef p → ef q ≤ 0ℚ → eπ p ≡ eπ q →
    ∃ λ c → Seam f H c × eπ c ≡ eπ p
  crossing {p} {q} Hp Hq 0≤fp fq≤0 πeq with Q.<-cmp 0ℚ (ef p)
  ... | tri≈ _ 0≈fp _ = p , (Hp , sym 0≈fp) , refl
  ... | tri< fp>0 _ _ with Q.<-cmp (ef q) 0ℚ
  ...   | tri≈ _ fq≈0 _ = q , (Hq , fq≈0) , sym πeq
  ...   | tri< fq<0 _ _ =
          Blend.mix s p q , (conv s Hp Hq , Cut.on-line f fp>0 fq<0)
        , constant-on-segment π s refl (sym πeq)
    where s = Cut.s f fp>0 fq<0
  ...   | tri> _ _ fq>0 = ⊥-elim (Q.≤⇒≯ fq≤0 fq>0)
  crossing Hp Hq 0≤fp fq≤0 πeq | tri> _ _ fp<0 = ⊥-elim (Q.≤⇒≯ 0≤fp fp<0)

  -- Cover: a value of π on H is a value on one of the two pieces.
  cover : ∀ {t} → Values π H t →
    Values π (Upper f H) t ⊎ Values π (Lower f H) t
  cover (x , Hx , e) with Q.≤-total 0ℚ (ef x)
  ... | inj₁ 0≤fx = inj₁ (x , (Hx , 0≤fx) , e)
  ... | inj₂ fx≤0 = inj₂ (x , (Hx , fx≤0) , e)

  -- Overlap, forward: a value attained on both pieces is attained on the seam.
  seam-overlap : ∀ {t} → Values π (Upper f H) t → Values π (Lower f H) t →
    Values π (Seam f H) t
  seam-overlap (p , (Hp , 0≤fp) , ep) (q , (Hq , fq≤0) , eq) with
    crossing Hp Hq 0≤fp fq≤0 (trans ep (sym eq))
  ... | c , sc , ec = c , sc , trans ec ep

  -- Overlap, backward: a seam value is attained on both pieces.
  seam-upper : ∀ {t} → Values π (Seam f H) t → Values π (Upper f H) t
  seam-upper (x , (Hx , fx≡0) , e) = x , (Hx , Q.≤-reflexive (sym fx≡0)) , e

  seam-lower : ∀ {t} → Values π (Seam f H) t → Values π (Lower f H) t
  seam-lower (x , (Hx , fx≡0) , e) = x , (Hx , Q.≤-reflexive fx≡0) , e
