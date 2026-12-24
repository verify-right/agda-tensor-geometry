{-# OPTIONS --safe --without-K #-}
-- The crossings of a cut lie on edges of the walk.
--
-- Let X cut the closed walk D ++ U by ⟨u,·⟩ ≥ c (Arithmetic.ClipDecomp.Cut).
-- The crossing x₁ X lies on the segment between two vertices of the walk, and so does x₂ X.
-- This strengthens Arithmetic.CutCrossHull (which only places them in the vertex hull).
--
-- Theorem `cross₁-edge`, `cross₂-edge`:
--   ∃ a b. a, b ∈ vertices p₀ (D ++ U) and x₁ X ∈ conv {a, b}.
module Arithmetic.CutCrossEdge where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipExit using (Walk; nil; cons)
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_; ∃)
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

  blend : ∀ t a e → add (scale (1ℚ - t) a) (scale t (add a e)) ≡ add a (scale t e)
  blend t (a₁ , a₂) (e₁ , e₂) = cong₂ _,_ (l t a₁ e₁) (l t a₂ e₂)
    where
    l : ∀ t a e → (1ℚ - t) * a + t * (a + e) ≡ a + t * e
    l = solve-∀

  -- x = a + t·e, 0 ≤ t ≤ 1, lies on [a, a + e].
  on-edge : ∀ {a b : Point} {t : ℚ} {x} → 0ℚ ≤ t → t ≤ 1ℚ → add (scale (1ℚ - t) a) (scale t b) ≡ x →
    Conv (∈L (a ∷ b ∷ [])) x
  on-edge {a} {b} {t} t≥0 t≤1 refl = conv-mix (1ℚ - t) t
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ t))) (Q.+-monoˡ-≤ (- t) t≤1)) t≥0 (l t) (gen (here refl)) (gen (there (here refl)))
    where
    l : ∀ t → (1ℚ - t) + t ≡ 1ℚ
    l = solve-∀

module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  private
    lift : ∀ {x} → x ∈ vertices p₀ (D₁ ++ ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃) → x ∈ vertices p₀ (D ++ U)
    lift = subst (λ E → _ ∈ vertices p₀ E) (sym edges-eq)

  cross₁-edge : ∃ λ a → ∃ λ b → a ∈ vertices p₀ (D ++ U) × b ∈ vertices p₀ (D ++ U) × Conv (∈L (a ∷ b ∷ [])) (x₁ X)
  cross₁-edge = q , add q ed
    , lift (join walk-pre (start∈ q (ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃)))
    , lift (join walk-pre (there (start∈ (add q ed) ((D₃ ++ U₁) ++ ed′ ∷ U₃))))
    , on-edge t≥0 t≤1 (blend t q ed)

  cross₂-edge : ∃ λ a → ∃ λ b → a ∈ vertices p₀ (D ++ U) × b ∈ vertices p₀ (D ++ U) × Conv (∈L (a ∷ b ∷ [])) (x₂ X)
  cross₂-edge = r , add r ed′
    , lift (join walk-pre (there (join walk-mid (start∈ r (ed′ ∷ U₃)))))
    , lift (join walk-pre (there (join walk-mid (there (start∈ (add r ed′) U₃)))))
    , on-edge s≥0 s≤1 (blend s r ed′)
