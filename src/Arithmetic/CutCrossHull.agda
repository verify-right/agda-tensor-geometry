{-# OPTIONS --safe --without-K #-}
-- The crossing points of a cut lie in the hull of the walk.
--
-- Let X cut the closed walk D ++ U by ⟨u,·⟩ ≥ c (Arithmetic.ClipDecomp.Cut).
-- The crossing x₁ = q + t·ed lies on the edge from q to q + ed, and
-- x₂ = r + s·ed′ on the edge from r to r + ed′. Both edges join vertices
-- of D ++ U, so x₁ and x₂ lie in the hull of its vertices.
--
-- Theorem `cross₁-hull`, `cross₂-hull`.
-- Conv (∈L (vertices p₀ (D ++ U))) (x₁ X) and the same for x₂ X.
module Arithmetic.CutCrossHull where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipExit using (Walk; nil; cons)
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ClipWalk using (walk-end∈)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; [] ; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base using (ℚ; -_; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mix)

private
  join : ∀ {p A q B x} → Walk p A q → x ∈ vertices q B → x ∈ vertices p (A ++ B)
  join nil m = m
  join (cons w) m = there (join w m)

  start∈ : ∀ p es → p ∈ vertices p es
  start∈ p [] = here refl
  start∈ p (e ∷ es) = here refl

  -- (1 − t)·a + t·(a + e) = a + t·e
  blend : ∀ t a e → add (scale (1ℚ - t) a) (scale t (add a e)) ≡ add a (scale t e)
  blend t (a₁ , a₂) (e₁ , e₂) = cong₂ _,_ (l t a₁ e₁) (l t a₂ e₂)
    where
    l : ∀ t a e → (1ℚ - t) * a + t * (a + e) ≡ a + t * e
    l = solve-∀

module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  private
    V = ∈L (vertices p₀ (D ++ U))
    lift : ∀ {x} → x ∈ vertices p₀ (D₁ ++ ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃) → x ∈ vertices p₀ (D ++ U)
    lift = subst (λ E → _ ∈ vertices p₀ E) (sym edges-eq)

    edge-hull : ∀ {a b : Point} {t : ℚ} → 0ℚ ≤ t → t ≤ 1ℚ → Conv V a → Conv V b →
      Conv V (add (scale (1ℚ - t) a) (scale t b))
    edge-hull {t = t} t≥0 t≤1 ca cb = conv-mix (1ℚ - t) t (Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ t))) (Q.+-monoˡ-≤ (- t) t≤1)) t≥0 (l t) ca cb
      where
      l : ∀ t → (1ℚ - t) + t ≡ 1ℚ
      l = solve-∀

  cross₁-hull : Conv V (x₁ X)
  cross₁-hull = subst (Conv V) (blend t q ed)
    (edge-hull t≥0 t≤1
      (gen (lift (join walk-pre (start∈ q (ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃)))))
      (gen (lift (join walk-pre (there (start∈ (add q ed) ((D₃ ++ U₁) ++ ed′ ∷ U₃)))))))

  cross₂-hull : Conv V (x₂ X)
  cross₂-hull = subst (Conv V) (blend s r ed′)
    (edge-hull s≥0 s≤1
      (gen (lift (join walk-pre (there (join walk-mid (start∈ r (ed′ ∷ U₃)))))))
      (gen (lift (join walk-pre (there (join walk-mid (there (start∈ (add r ed′) U₃))))))))
