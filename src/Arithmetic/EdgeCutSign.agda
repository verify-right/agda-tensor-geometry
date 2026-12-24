{-# OPTIONS --safe --without-K #-}
-- The sign convention of the edge cut agrees with that of CutDataCrossings.
--
-- mk-cut signs a point by sign-of (orient p q x), with orient p q x = edgeK p q − ⟨edgeN p q, x⟩.
-- cutData-of-crossings signs by signOf (form u c), positive where ⟨u,x⟩ > c. With
-- u = −edgeN p q and c = −edgeK p q the two coincide (`signOf-orient`); the point b of Z
-- with orient < 0 is then the point above the line and a (orient > 0) the point below.
module Arithmetic.EdgeCutSign where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutSeamSites using (signOf)
open import Arithmetic.EdgeCutGeometry using (sign-of)
open import Arithmetic.HullHalfPlane using (edgeN; edgeK; orient-affine)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Arithmetic.SeamCrossings using (form)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Rational.Base using (0ℚ; ℚ; -_; _-_; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- The direction −edgeN p q and level −edgeK p q.
negN : Point → Point → Vec
negN p q = neg (edgeN p q)

negK : Point → Point → ℚ
negK p q = - edgeK p q

eval-orient : ∀ p q x → AffineForm.eval (form (negN p q) (negK p q)) x ≡ orient p q x
eval-orient p q x = trans (lem (edgeN p q) (edgeK p q) x) (sym (orient-affine p q x))
  where
  lem : ∀ n k x → AffineForm.eval (form (neg n) (- k)) x ≡ k - dot n x
  lem (n₁ , n₂) k (x₁ , x₂) = go n₁ n₂ k x₁ x₂
    where go : ∀ n₁ n₂ k x₁ x₂ → (- n₁) * x₁ + (- n₂) * x₂ + - (- k) ≡ k - (n₁ * x₁ + n₂ * x₂)
          go = solve-∀

signOf-eval : ∀ f x → signOf f x ≡ sign-of (AffineForm.eval f x)
signOf-eval f x with Q.<-cmp 0ℚ (AffineForm.eval f x)
... | tri< _ _ _ = refl
... | tri≈ _ _ _ = refl
... | tri> _ _ _ = refl

-- The two sign conventions agree.
signOf-orient : ∀ p q x → signOf (form (negN p q) (negK p q)) x ≡ sign-of (orient p q x)
signOf-orient p q x = trans (signOf-eval _ x) (cong sign-of (eval-orient p q x))
