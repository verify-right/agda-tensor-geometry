{-# OPTIONS --safe --without-K #-}
-- The carrier ℚ² read as a + b√2, ordered componentwise.
--
-- This is an ordered abelian group with a rational scaling
-- (Arithmetic.OrderedGroup). Its order is finer than the real order of
-- a + b√2: x ≤ y here implies x ≤ y in ℝ, so every inequality proved in
-- this carrier is true for the real lengths. It lets a length such as
-- ‖(1,1)‖ = √2 = (0, 1) be a value although it is not rational.
--
-- `sqrt2²` records that (0, 1)² = (2, 0). Lengths along the diagonal
-- (t, t) are the witnesses of Arithmetic.EuclidLength with
-- ℓ² = norm² in this ring: `diagonal-square`.
module Arithmetic.QuadraticLength where

open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling; ℚ-group; ℚ-scaling)
open import Arithmetic.ConvexSplit using (Point; Split; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutSiteHull using (module Over; affine-length; affine-laws)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

-- a + b√2
ℚ√2 : Set
ℚ√2 = ℚ × ℚ

infix 4 _≤²_
_≤²_ : ℚ√2 → ℚ√2 → Set
(a , b) ≤² (c , d) = a ≤ c × b ≤ d

_+²_ : ℚ√2 → ℚ√2 → ℚ√2
(a , b) +² (c , d) = a + c , b + d

-²_ : ℚ√2 → ℚ√2
-² (a , b) = - a , - b

_*²_ : ℚ√2 → ℚ√2 → ℚ√2
(a , b) *² (c , d) = a * c + (1ℚ + 1ℚ) * (b * d) , a * d + b * c

√2 : ℚ√2
√2 = 0ℚ , 1ℚ

embed : ℚ → ℚ√2
embed a = a , 0ℚ

ℚ√2-group : OrderedAbelianGroup _ _
ℚ√2-group = record
  { Carrier = ℚ√2 ; _≤_ = _≤²_ ; _+_ = _+²_ ; 0# = 0ℚ , 0ℚ ; -_ = -²_
  ; +-assoc = λ (a , b) (c , d) (e , f) → cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)
  ; +-comm = λ (a , b) (c , d) → cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)
  ; +-identityˡ = λ (a , b) → cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b)
  ; +-inverseʳ = λ (a , b) → cong₂ _,_ (Q.+-inverseʳ a) (Q.+-inverseʳ b)
  ; ≤-reflexive = λ { refl → Q.≤-refl , Q.≤-refl }
  ; ≤-trans = λ (h₁ , h₂) (k₁ , k₂) → Q.≤-trans h₁ k₁ , Q.≤-trans h₂ k₂
  ; ≤-antisym = λ (h₁ , h₂) (k₁ , k₂) → cong₂ _,_ (Q.≤-antisym h₁ k₁) (Q.≤-antisym h₂ k₂)
  ; +-mono-≤ = λ (h₁ , h₂) (k₁ , k₂) → Q.+-mono-≤ h₁ k₁ , Q.+-mono-≤ h₂ k₂ }

ℚ√2-scaling : Scaling ℚ√2-group
ℚ√2-scaling = record
  { _⊙_ = λ k (a , b) → k * a , k * b
  ; ⊙-+ = λ k m (a , b) → cong₂ _,_ (Q.*-distribʳ-+ a k m) (Q.*-distribʳ-+ b k m)
  ; ⊙-one = λ (a , b) → cong₂ _,_ (Q.*-identityˡ a) (Q.*-identityˡ b) }

sqrt2² : √2 *² √2 ≡ embed (1ℚ + 1ℚ)
sqrt2² = refl

-- The length of the vector between points on the line y = x, in the
-- coordinate x: |x_p − x_q| √2.
diagonal-length : Point → Point → ℚ√2
diagonal-length p q = 0ℚ , affine-length (affine 1ℚ 0ℚ 0ℚ) p q

private
  mul-zero : ∀ k → k * 0ℚ ≡ 0ℚ
  mul-zero = Q.*-zeroʳ

diagonal-laws : Over.LengthLawsG ℚ√2-group ℚ√2-scaling diagonal-length
diagonal-laws = record
  { near = λ s p q → cong₂ _,_ (sym (mul-zero (Split.v s))) (A.near s p q)
  ; far = λ s p q → cong₂ _,_ (sym (mul-zero (Split.u s))) (A.far s p q) }
  where
  module A = Over.LengthLawsG (affine-laws (affine 1ℚ 0ℚ 0ℚ))

-- The Euclidean length witness for vectors on the diagonal:
-- ℓ² = ‖p − q‖² for p = (s, s), q = (t, t), with ℓ = |s − t| √2.
open import Arithmetic.ConvexSplit using (diff)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.EuclidNewton using (square-nonneg)

private
  abs-square : ∀ u → ∣ u ∣ * ∣ u ∣ ≡ u * u
  abs-square u = trans (sym (Q.∣p*q∣≡∣p∣*∣q∣ u u)) (Q.0≤p⇒∣p∣≡p (square-nonneg u))

  twice : ∀ s t → (1ℚ * s + 0ℚ * s + 0ℚ - (1ℚ * t + 0ℚ * t + 0ℚ))
                * (1ℚ * s + 0ℚ * s + 0ℚ - (1ℚ * t + 0ℚ * t + 0ℚ)) * (1ℚ + 1ℚ)
        ≡ (s - t) * (s - t) + (s - t) * (s - t)
  twice = solve-∀

-- (0, u)² = (2u², 0).
pure-square : ∀ u → (0ℚ , u) *² (0ℚ , u) ≡ ((1ℚ + 1ℚ) * (u * u) , 0ℚ)
pure-square u = cong₂ _,_
  (trans (cong (_+ (1ℚ + 1ℚ) * (u * u)) (Q.*-zeroˡ 0ℚ)) (Q.+-identityˡ _))
  (trans (cong₂ _+_ (Q.*-zeroˡ u) (Q.*-zeroʳ u)) (Q.+-identityˡ 0ℚ))

private
  abs-twice : ∀ u → (1ℚ + 1ℚ) * (∣ u ∣ * ∣ u ∣) ≡ u * u * (1ℚ + 1ℚ)
  abs-twice u = trans (cong ((1ℚ + 1ℚ) *_) (abs-square u)) (Q.*-comm (1ℚ + 1ℚ) (u * u))

diagonal-square : ∀ s t →
  diagonal-length (s , s) (t , t) *² diagonal-length (s , s) (t , t)
  ≡ embed (norm² (diff (s , s) (t , t)))
diagonal-square s t =
  trans (pure-square (∣ 1ℚ * s + 0ℚ * s + 0ℚ - (1ℚ * t + 0ℚ * t + 0ℚ) ∣))
    (cong₂ _,_ (trans (abs-twice (1ℚ * s + 0ℚ * s + 0ℚ - (1ℚ * t + 0ℚ * t + 0ℚ))) (twice s t)) refl)
