{-# OPTIONS --safe --without-K #-}
-- The vertices of the cut-off closed walk.
--
-- Let X cut the closed walk D ++ U by ⟨u,·⟩ ≥ c (Arithmetic.ClipDecomp), with
-- crossing points x₁, x₂ (Arithmetic.ClipHull). The cut-off run
-- (Arithmetic.ClipPerimeter.run) goes from x₁ to x₂; closed by its chord
-- neg (sumV run) it is a closed walk from x₁.
--
-- Theorem `cut-vertices`. A point is a vertex of this closed walk iff it is a
-- crossing point or a vertex of the middle walk D₃ ++ U₁ from q + ed:
--
--     x ∈ vertices x₁ (run X ++ neg (sumV (run X)) ∷ [])  ⇔  GenCut X x,
--     GenCut X x = x ≡ x₁ ⊎ x ≡ x₂ ⊎ x ∈ vertices (q + ed) (D₃ ++ U₁).
--
-- Every middle vertex satisfies ⟨u,x⟩ < c (Cut.mid-out); the crossing points
-- satisfy ⟨u,x⟩ = c.
--
-- Corollary `cut-hull`: the hull of these vertices is the hull of GenCut X.
module Arithmetic.ClipCutHull where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (x₁; x₂; chord)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipExit using (Walk; nil; cons)
open import Arithmetic.ClipWalk
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.PolygonRotate using (vertices-join₁)
open import Arithmetic.ProjectionChain using (Vec; vertices; neg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; conv-mono)

private
  -- (a + v) + (-v) = a
  back : ∀ a v → add (add a v) (neg v) ≡ a
  back (a₁ , a₂) (v₁ , v₂) = cong₂ _,_ (l a₁ v₁) (l a₂ v₂)
    where
    l : ∀ a v → (a + v) + (- v) ≡ a
    l = solve-∀

  add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
  add-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  join : ∀ {p A q B x} → Walk p A q → x ∈ vertices q B → x ∈ vertices p (A ++ B)
  join nil m = m
  join (cons w) m = there (join w m)

module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  GenCut : Point → Set
  GenCut x = x ≡ x₁ X ⊎ (x ≡ x₂ X ⊎ x ∈ vertices (add q ed) (D₃ ++ U₁))

  private
    M = D₃ ++ U₁

    start : add (x₁ X) (scale (1ℚ - t) ed) ≡ add q ed
    start = trans (add-assoc q (scale t ed) (scale (1ℚ - t) ed)) (cong (add q) exit-pieces)

    close : add (x₂ X) (neg (sumV (run X))) ≡ x₁ X
    close = trans (cong (λ z → add z (neg (sumV (run X)))) (sym (chord X))) (back (x₁ X) (sumV (run X)))

    -- the tail of the closed walk after the first edge
    tail : List Vec
    tail = M ++ scale s ed′ ∷ neg (sumV (run X)) ∷ []

    split : (run X ++ neg (sumV (run X)) ∷ []) ≡ scale (1ℚ - t) ed ∷ tail
    split = cong (scale (1ℚ - t) ed ∷_) (++-assoc M (scale s ed′ ∷ []) (neg (sumV (run X)) ∷ []))

    last : ∀ {x} → x ∈ vertices r (scale s ed′ ∷ neg (sumV (run X)) ∷ []) → x ≡ x₂ X ⊎ x ≡ x₁ X ⊎ x ≡ r
    last (here eq) = inj₂ (inj₂ eq)
    last (there (here eq)) = inj₁ eq
    last (there (there (here eq))) = inj₂ (inj₁ (trans eq close))

  cut-gen : ∀ {x} → x ∈ vertices (x₁ X) (run X ++ neg (sumV (run X)) ∷ []) → GenCut x
  cut-gen {x} m = go (subst (λ E → x ∈ vertices (x₁ X) E) split m)
    where
    go : x ∈ vertices (x₁ X) (scale (1ℚ - t) ed ∷ tail) → GenCut x
    go (here eq) = inj₁ eq
    go (there m′) = go′ (vertices-++ walk-mid (subst (λ z → x ∈ vertices z tail) start m′))
      where
      go′ : x ∈ vertices (add q ed) M ⊎ x ∈ vertices r (scale s ed′ ∷ neg (sumV (run X)) ∷ []) → GenCut x
      go′ (inj₁ m₂) = inj₂ (inj₂ m₂)
      go′ (inj₂ m₂) = h (last m₂)
        where
        h : x ≡ x₂ X ⊎ x ≡ x₁ X ⊎ x ≡ r → GenCut x
        h (inj₁ e) = inj₂ (inj₁ e)
        h (inj₂ (inj₁ e)) = inj₁ e
        h (inj₂ (inj₂ e)) = inj₂ (inj₂ (subst (_∈ vertices (add q ed) M) (sym e) (walk-end∈ walk-mid)))

  gen-cut : ∀ {x} → GenCut x → x ∈ vertices (x₁ X) (run X ++ neg (sumV (run X)) ∷ [])
  gen-cut {x} g = subst (λ E → x ∈ vertices (x₁ X) E) (sym split) (go g)
    where
    tail-from : ∀ {y} → y ∈ vertices (add q ed) tail → y ∈ vertices (x₁ X) (scale (1ℚ - t) ed ∷ tail)
    tail-from m = there (subst (λ z → _ ∈ vertices z tail) (sym start) m)

    go : GenCut x → x ∈ vertices (x₁ X) (scale (1ℚ - t) ed ∷ tail)
    go (inj₁ eq) = here eq
    go (inj₂ (inj₁ eq)) = tail-from (join walk-mid (there (here eq)))
    go (inj₂ (inj₂ m)) = tail-from (vertices-join₁ (add q ed) M _ m)

  cut-hull : ∀ {x} →
    (Conv (∈L (vertices (x₁ X) (run X ++ neg (sumV (run X)) ∷ []))) x → Conv GenCut x) ×
    (Conv GenCut x → Conv (∈L (vertices (x₁ X) (run X ++ neg (sumV (run X)) ∷ []))) x)
  cut-hull = conv-mono cut-gen , conv-mono gen-cut
