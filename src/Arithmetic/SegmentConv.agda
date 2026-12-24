{-# OPTIONS --safe --without-K #-}
-- A point of the segment [a, b] is a convex combination of a and b.
module Arithmetic.SegmentConv where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂; cong₂)
open Calc QPlane using (Conv; gen; conv-mix)

private
  comb : ∀ a b t → add a (scale t (diff b a)) ≡ add (scale (1ℚ - t) a) (scale t b)
  comb (a₁ , a₂) (b₁ , b₂) t = cong₂ _,_ (go a₁ b₁ t) (go a₂ b₂ t)
    where
    go : ∀ x y t → x + t * (y - x) ≡ (1ℚ - t) * x + t * y
    go = solve-∀

  e1 : ∀ t → t + (- t) ≡ 0ℚ
  e1 = solve-∀
  e2 : ∀ t → 1ℚ + (- t) ≡ 1ℚ - t
  e2 = solve-∀

  e3 : ∀ t → (1ℚ - t) + t ≡ 1ℚ
  e3 = solve-∀

  0≤1-t : ∀ {t} → t ≤ 1ℚ → 0ℚ ≤ 1ℚ - t
  0≤1-t {t} t≤1 = subst₂ _≤_ (e1 t) (e2 t) (Q.+-mono-≤ t≤1 (Q.≤-refl {(- t)}))

seg-conv : ∀ {a b z} → Seg a b z → Conv (∈L (a ∷ b ∷ [])) z
seg-conv {a} {b} (t , 0≤t , t≤1 , refl) =
  subst (Conv (∈L (a ∷ b ∷ []))) (sym (comb a b t))
    (conv-mix (1ℚ - t) t (0≤1-t t≤1) 0≤t (e3 t)
      (gen (here refl)) (gen (there (here refl))))
