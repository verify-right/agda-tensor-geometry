{-# OPTIONS --safe --without-K #-}
-- Executable example for Arithmetic.CutGeometryDual.
--
-- The triangle A = (0,0), B = (4,0), C = (0,2) is cut by the line y = 1
-- (f = y − 1) and projected to x (π = x). No vertex lies on the line.
--   upper piece: generator C and the crossings (0,1), (2,1)  → π ∈ [0, 2]
--   lower piece: generators A, B and the same crossings      → π ∈ [0, 4]
-- The certificate lists the generator bounds, the crossing bounds and the
-- attaining generators; the extremes, the endpoints and the width item
--   (2 − 0) + (4 − 0) = (hull length 4) + (seam length 2)
-- follow without any polygon adjacency.
module Arithmetic.CutGeometryDualExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryDual
open import Arithmetic.CutGeometryWidth using (Endpoints; item; seam-out)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.ProjectionCutSum using (CutItem; module CutItem)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (ℤ; +_; +<+; +≤+)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (*<*; *≤*; ℚ; 0ℚ; 1ℚ; -_; _+_; _-_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (True; toWitness)

π f : AffineForm
π = affine 1ℚ 0ℚ 0ℚ
f = affine 0ℚ 1ℚ (- 1ℚ)

A B C : Point
A = 0ℚ , 0ℚ
B = ι (+ 4) , 0ℚ
C = 0ℚ , ι (+ 2)

V′ : List Point
V′ = A ∷ B ∷ C ∷ []

≤! : ∀ {x y} {w : True (x Q.≤? y)} → x ≤ y
≤! {w = w} = toWitness w

<! : ∀ {x y} {w : True (x Q.<? y)} → x < y
<! {w = w} = toWitness w

-- Which generator has which sign of f.
positive-C : ∀ {u} → u ∈ V′ → 0ℚ < AffineForm.eval f u → u ≡ C
positive-C (here refl) (*<* ())
positive-C (there (here refl)) (*<* ())
positive-C (there (there (here refl))) _ = refl

negative-AB : ∀ {v} → v ∈ V′ → AffineForm.eval f v < 0ℚ → (v ≡ A) ⊎ (v ≡ B)
negative-AB (here refl) _ = inj₁ refl
negative-AB (there (here refl)) _ = inj₂ refl
negative-AB (there (there (here refl))) (*<* (+<+ ()))

nonneg-C : ∀ {u} → u ∈ V′ → 0ℚ ≤ AffineForm.eval f u → u ≡ C
nonneg-C (here refl) (*≤* ())
nonneg-C (there (here refl)) (*≤* ())
nonneg-C (there (there (here refl))) _ = refl

nonpos-AB : ∀ {v} → v ∈ V′ → AffineForm.eval f v ≤ 0ℚ → (v ≡ A) ⊎ (v ≡ B)
nonpos-AB (here refl) _ = inj₁ refl
nonpos-AB (there (here refl)) _ = inj₂ refl
nonpos-AB (there (there (here refl))) (*≤* (+≤+ ()))

cert : Certificate π f V′ (+ 0) (+ 2) (+ 0) (+ 4)
cert = record
  { upper-lo-gen = λ m s → by-C m s
  ; upper-hi-gen = λ m s → by-C′ m s
  ; lower-lo-gen = λ m s → by-AB m s
  ; lower-hi-gen = λ m s → by-AB′ m s
  ; cross-lo-upper = λ mu mv pu nv → cross-lo mu mv pu nv
  ; cross-hi-upper = λ mu mv pu nv → cross-hi₂ mu mv pu nv
  ; cross-lo-lower = λ mu mv pu nv → cross-lo mu mv pu nv
  ; cross-hi-lower = λ mu mv pu nv → cross-hi₄ mu mv pu nv
  ; attains-lo-upper = retained (there (there (here refl))) ≤! refl
  ; attains-hi-upper = crossed {u = C} {v = B} (there (there (here refl))) (there (here refl)) <! <! refl
  ; attains-lo-lower = retained (here refl) ≤! refl
  ; attains-hi-lower = retained (there (here refl)) ≤! refl
  }
  where
  by-C : ∀ {v} → v ∈ V′ → 0ℚ ≤ AffineForm.eval f v → ι (+ 0) ≤ AffineForm.eval π v
  by-C m s with nonneg-C m s
  ... | refl = ≤!
  by-C′ : ∀ {v} → v ∈ V′ → 0ℚ ≤ AffineForm.eval f v → AffineForm.eval π v ≤ ι (+ 2)
  by-C′ m s with nonneg-C m s
  ... | refl = ≤!
  by-AB : ∀ {v} → v ∈ V′ → AffineForm.eval f v ≤ 0ℚ → ι (+ 0) ≤ AffineForm.eval π v
  by-AB m s with nonpos-AB m s
  ... | inj₁ refl = ≤!
  ... | inj₂ refl = ≤!
  by-AB′ : ∀ {v} → v ∈ V′ → AffineForm.eval f v ≤ 0ℚ → AffineForm.eval π v ≤ ι (+ 4)
  by-AB′ m s with nonpos-AB m s
  ... | inj₁ refl = ≤!
  ... | inj₂ refl = ≤!
  cross-lo : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < AffineForm.eval f u → AffineForm.eval f v < 0ℚ →
    ι (+ 0) * (AffineForm.eval f u - AffineForm.eval f v) ≤
    AffineForm.eval f u * AffineForm.eval π v - AffineForm.eval f v * AffineForm.eval π u
  cross-lo mu mv pu nv with positive-C mu pu | negative-AB mv nv
  ... | refl | inj₁ refl = ≤!
  ... | refl | inj₂ refl = ≤!
  cross-hi₂ : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < AffineForm.eval f u → AffineForm.eval f v < 0ℚ →
    AffineForm.eval f u * AffineForm.eval π v - AffineForm.eval f v * AffineForm.eval π u ≤
    ι (+ 2) * (AffineForm.eval f u - AffineForm.eval f v)
  cross-hi₂ mu mv pu nv with positive-C mu pu | negative-AB mv nv
  ... | refl | inj₁ refl = ≤!
  ... | refl | inj₂ refl = ≤!
  cross-hi₄ : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < AffineForm.eval f u → AffineForm.eval f v < 0ℚ →
    AffineForm.eval f u * AffineForm.eval π v - AffineForm.eval f v * AffineForm.eval π u ≤
    ι (+ 4) * (AffineForm.eval f u - AffineForm.eval f v)
  cross-hi₄ mu mv pu nv with positive-C mu pu | negative-AB mv nv
  ... | refl | inj₁ refl = ≤!
  ... | refl | inj₂ refl = ≤!

E : Endpoints π f (hull-convex {_∈ V′}) (+ 0) (+ 2) (+ 0) (+ 4)
E = endpoints-of π f V′ cert

-- The seam contains the point (1, 1) with π = 1.
seam-value : Values π (Seam f (Hull (_∈ V′))) (ι (+ 1))
seam-value = seam-out π f (hull-convex {_∈ V′}) (+ 0) (+ 2) (+ 0) (+ 4) E
  ((≤! , ≤!) , (≤! , ≤!))

cutItem : CutItem
cutItem = item π f (hull-convex {_∈ V′}) (+ 0) (+ 2) (+ 0) (+ 4) E seam-value (+ 1)

pieces-computed : CutItem.piece⁺ cutItem ≡ + 2 × CutItem.piece⁻ cutItem ≡ + 4
pieces-computed = refl , refl

hull-seam-computed : CutItem.hull cutItem ≡ + 4 × CutItem.seam cutItem ≡ + 2
hull-seam-computed = refl , refl
