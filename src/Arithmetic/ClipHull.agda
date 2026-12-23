{-# OPTIONS --safe --without-K #-}
-- The vertices of a clipped closed walk.
--
-- Let X cut the closed walk D ++ U from p₀ by ⟨u,·⟩ ≥ c (Arithmetic.ClipDecomp)
-- and let x₁ = q + t·ed, x₂ = r + s·ed′ be the two crossing points. The
-- clipped walk of Arithmetic.ClipPerimeter runs D₁, then to x₁, then along
-- the chord to x₂, then along U₃.
--
-- Theorem `clipped-vertices`. A point is a vertex of the clipped walk iff it
-- is a vertex of D ++ U with ⟨u,x⟩ ≥ c, or a crossing point:
--
--     x ∈ vertices p₀ (clipped X)  ⇔  Gen X x,
--     Gen X x = (x ∈ vertices p₀ (D ++ U) × c ≤ ⟨u,x⟩) ⊎ x ≡ x₁ ⊎ x ≡ x₂.
--
-- Corollary `clipped-hull`: the convex hull of the vertices of the clipped
-- walk is conv ({v ∈ V | ⟨u,v⟩ ≥ c} ∪ {x₁, x₂}).
module Arithmetic.ClipHull where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipExit using (Walk; nil; cons)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWalk
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.PolygonRotate using (vertices-join₁)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Mem
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono)

private
  add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
  add-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  -- q + a + (b + (m + (e + 0))) = ((q + (a + b)) + m) + e
  lem : ∀ q a b m e → add (add q a) (add b (add m (add e (0ℚ , 0ℚ)))) ≡ add (add (add q (add a b)) m) e
  lem (q₁ , q₂) (a₁ , a₂) (b₁ , b₂) (m₁ , m₂) (e₁ , e₂) = cong₂ _,_ (l q₁ a₁ b₁ m₁ e₁) (l q₂ a₂ b₂ m₂ e₂)
    where
    l : ∀ q a b m e → (q + a) + (b + (m + (e + 0ℚ))) ≡ ((q + (a + b)) + m) + e
    l = solve-∀

  join : ∀ {p A q B x} → Walk p A q → x ∈ vertices q B → x ∈ vertices p (A ++ B)
  join nil m = m
  join (cons w) m = there (join w m)

module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  -- The crossing points.
  x₁ x₂ : Point
  x₁ = add q (scale t ed)
  x₂ = add r (scale s ed′)

  -- Vertices of D ++ U in the half-plane, and the crossing points.
  Gen : Point → Set
  Gen x = (x ∈ vertices p₀ (D ++ U) × c ≤ dot u x) ⊎ (x ≡ x₁ ⊎ x ≡ x₂)

  private
    M = D₃ ++ U₁

    r≡ : r ≡ add (add q ed) (sumV M)
    r≡ = walk-unique walk-mid (walk-total (add q ed) M)

  -- The chord closes the cut-off run.
  chord : add x₁ (sumV (run X)) ≡ x₂
  chord = trans (cong (λ z → add (add q (scale t ed)) (add (scale (1ℚ - t) ed) z)) (sumV-++ M (scale s ed′ ∷ [])))
      (trans (lem q (scale t ed) (scale (1ℚ - t) ed) (sumV M) (scale s ed′))
      (trans (cong (λ z → add (add (add q z) (sumV M)) (scale s ed′)) exit-pieces)
        (cong (λ z → add z (scale s ed′)) (sym r≡))))

  private
    after : add (add x₁ (sumV (run X))) (scale (1ℚ - s) ed′) ≡ add r ed′
    after = trans (cong (λ z → add z (scale (1ℚ - s) ed′)) chord)
      (trans (add-assoc r (scale s ed′) (scale (1ℚ - s) ed′)) (cong (add r) entry-pieces))

    q≡ : q ≡ add p₀ (sumV D₁)
    q≡ = walk-unique walk-pre (walk-total p₀ D₁)

    D₁⊆ : ∀ {x} → x ∈ vertices p₀ D₁ → x ∈ vertices p₀ (D ++ U)
    D₁⊆ m = subst (λ E → _ ∈ vertices p₀ E) (sym edges-eq) (vertices-join₁ p₀ D₁ (ed ∷ M ++ ed′ ∷ U₃) m)

    post⊆ : ∀ {x} → x ∈ vertices (add r ed′) U₃ → x ∈ vertices p₀ (D ++ U)
    post⊆ m = subst (λ E → _ ∈ vertices p₀ E) (sym edges-eq)
      (join walk-pre (there (join walk-mid (there m))))

  -- Every vertex of the clipped walk is generated.
  clipped-gen : ∀ {x} → x ∈ vertices p₀ (clipped X) → Gen x
  clipped-gen {x} m with vertices-++ walk-pre m
  ... | inj₁ m₁ = inj₁ (D₁⊆ m₁ , All.lookup pre-in (Mem.∈-map⁺ (dot u) m₁))
  ... | inj₂ (here eq) = inj₁ (D₁⊆ (subst (_∈ vertices p₀ D₁) (sym eq) (walk-end∈ walk-pre)) ,
                                subst (λ z → c ≤ dot u z) (sym eq) q-in)
  ... | inj₂ (there (here eq)) = inj₂ (inj₁ eq)
  ... | inj₂ (there (there (here eq))) = inj₂ (inj₂ (trans eq chord))
  ... | inj₂ (there (there (there m′))) =
    inj₁ (post⊆ m″ , post-in m″)
    where
    m″ : x ∈ vertices (add r ed′) U₃
    m″ = subst (λ z → x ∈ vertices z U₃) after m′

  -- Every generator is a vertex of the clipped walk.
  gen-clipped : ∀ {x} → Gen x → x ∈ vertices p₀ (clipped X)
  gen-clipped (inj₂ (inj₁ eq)) = join walk-pre (there (here eq))
  gen-clipped (inj₂ (inj₂ eq)) = join walk-pre (there (there (here (trans eq (sym chord)))))
  gen-clipped {x} (inj₁ (m , ge)) = go (vertices-++ walk-pre (subst (λ E → x ∈ vertices p₀ E) edges-eq m))
    where
    go : x ∈ vertices p₀ D₁ ⊎ x ∈ vertices q (ed ∷ M ++ ed′ ∷ U₃) → x ∈ vertices p₀ (clipped X)
    go (inj₁ m₁) = vertices-join₁ p₀ D₁ _ m₁
    go (inj₂ (here eq)) = vertices-join₁ p₀ D₁ _ (subst (_∈ vertices p₀ D₁) (sym eq) (walk-end∈ walk-pre))
    go (inj₂ (there m₁)) with vertices-++ walk-mid m₁
    ... | inj₁ m₂ = ⊥-elim (Q.≤⇒≯ ge (mid-out m₂))
    ... | inj₂ (here eq) = ⊥-elim (Q.≤⇒≯ ge (subst (λ z → dot u z < c) (sym eq) r-out))
    ... | inj₂ (there m₃) = join walk-pre (there (there (there (subst (λ z → x ∈ vertices z U₃) (sym after) m₃))))

-- The convex hull of the vertices of the clipped walk is the convex hull of
-- the vertices of D ++ U in the half-plane together with the crossing points.
clipped-hull : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) {x} →
  (Conv (∈L (vertices p₀ (clipped X))) x → Conv (Gen X) x) × (Conv (Gen X) x → Conv (∈L (vertices p₀ (clipped X))) x)
clipped-hull X = conv-mono (clipped-gen X) , conv-mono (gen-clipped X)
