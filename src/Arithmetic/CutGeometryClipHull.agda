{-# OPTIONS --safe --without-K #-}
-- Extremes of a projection on the pieces of a finite hull from the clipped
-- hull identity, without Lagrange duality.
--
-- Arithmetic.CutGeometryClipping proves
--   Upper f (Hull V) = Hull Gen⁺,   Lower f (Hull V) = Hull Gen⁻.
-- Here Gen⁺ is replaced by the explicit list `generators` of
-- Arithmetic.CutGeometryAuto (`upper-hull-generators`), and π is bounded on
-- the hull by its values on the generators (`hull-lo`). The minimum is the
-- smallest generator value; no multiplier is needed.
--
-- This gives the same results as Arithmetic.CutGeometryAuto.upper-piece and
-- lower-piece. The modules Arithmetic.CutLagrange (multiplier existence),
-- the multiplier lemmas of Arithmetic.CutGeometryDual (multiplier-on and the
-- four *-bound lemmas) and Arithmetic.CutGeometryDual.Certificate are no
-- longer needed for this purpose; they are kept.
module Arithmetic.CutGeometryClipHull where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryAuto
open import Arithmetic.CutGeometryClip using (Gen⁺)
open import Arithmetic.CutGeometryClipping
open import Arithmetic.CutGeometryDual using (hull-lo)
open import Arithmetic.CutGeometryHull using (upper-convex)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst)

module _ (π f : AffineForm) (V′ : List Point) where
  private
    eπ = AffineForm.eval π
    U = Upper f (Hull (_∈ V′))

  -- Gen⁺ points are generators.
  gen⁺-complete : ∀ {g} → Gen⁺ f V′ g → ∃ λ c → c ∈ generators π f V′ × proj₁ c ≡ g
  gen⁺-complete (inj₁ (m , p)) = ret-complete π f V′ m p
  gen⁺-complete (inj₂ (u , v , mu , mv , p , q , refl)) = cross-complete π f V′ mu mv p q

  -- The upper piece is the hull of the points of `generators`.
  GenPoint : Point → Set
  GenPoint g = ∃ λ c → c ∈ generators π f V′ × proj₁ c ≡ g

  upper-hull-generators : ∀ {x} → (U x → Hull GenPoint x) × (Hull GenPoint x → U x)
  upper-hull-generators = (λ Ux → hull-map gen⁺-complete (clip f V′ Ux)) , back
    where
    back : ∀ {x} → Hull GenPoint x → U x
    back (gen (c , cm , refl)) = proj₂ c
    back (mix s hp hq) = upper-convex f hull-convex s (back hp) (back hq)

  -- Minimum of π on the upper piece from a list that contains all of Gen⁺.
  min-from-clip : (cs : List (Cand π f V′)) →
    (∀ {g} → Gen⁺ f V′ g → ∃ λ c → c ∈ cs × proj₁ c ≡ g) → MinOrEmpty π U
  min-from-clip [] comp = inj₁ (λ {x} Ux → none (clip f V′ Ux))
    where
    none : ∀ {x} → Hull (Gen⁺ f V′) x → ⊥
    none (gen Gg) with comp Gg
    ... | _ , () , _
    none (mix s hp hq) = none hp
  min-from-clip (c ∷ cs) comp with argmin (λ c′ → eπ (proj₁ c′)) c cs
  ... | w , wm , wmin = inj₂ (eπ (proj₁ w) , bound , proj₁ w , proj₂ w , refl)
    where
    a = eπ (proj₁ w)
    at-gen : ∀ {g} → Gen⁺ f V′ g → a ≤ eπ g
    at-gen Gg with comp Gg
    ... | c′ , cm , e = Q.≤-trans (wmin cm) (Q.≤-reflexive (cong eπ e))
    bound : ∀ {x} → U x → a ≤ eπ x
    bound Ux = hull-lo π at-gen (clip f V′ Ux)

  min-upper-clip : MinOrEmpty π U
  min-upper-clip = min-from-clip (generators π f V′) gen⁺-complete

-- Pieces without duality.
upper-piece-clip : ∀ π f V′ → Piece π (Upper f (Hull (_∈ V′)))
upper-piece-clip π f V′ = piece {π} {Upper f (Hull (_∈ V′))}
  (min-upper-clip π f V′) (min-upper-clip (neg π) f V′)

lower-piece-clip : ∀ π f V′ → Piece π (Lower f (Hull (_∈ V′)))
lower-piece-clip π f V′ = piece {π} {Lower f H} (lift π) (lift (neg π))
  where
  H = Hull (_∈ V′)
  lift : ∀ g → MinOrEmpty g (Lower f H)
  lift g = min-or-empty-map {g} {Upper (neg f) H} {Lower f H}
    (proj₂ (Lower⇔Upper f H)) (proj₁ (Lower⇔Upper f H)) (min-upper-clip g (neg f) V′)
