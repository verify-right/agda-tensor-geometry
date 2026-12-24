{-# OPTIONS --safe --without-K #-}
-- A point z with (z - p) x (q - z) = 0 and (z - p) . (q - z) >= 0 lies on the segment [p, q].
-- Writing v = z - p and w = q - z, the hypotheses say that v and w are parallel and point the same way.
module Arithmetic.SegmentCollinear where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.Segment using (Seg; seg-left; between; norm²-nonneg; diff≡0⇒≡)
open import Arithmetic.EuclidNewton using (square-nonneg)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  -- v = z - p, w = q - z, u = q - p = v + w.
  orient-id : ∀ p z q → orient p q z + cross (diff z p) (diff q z) ≡ 0ℚ
  orient-id (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) = go p₁ p₂ z₁ z₂ q₁ q₂
    where
    go : ∀ p₁ p₂ z₁ z₂ q₁ q₂ →
      ((q₁ - p₁) * (z₂ - p₂) - (q₂ - p₂) * (z₁ - p₁)) + ((z₁ - p₁) * (q₂ - z₂) - (z₂ - p₂) * (q₁ - z₁)) ≡ 0ℚ
    go = solve-∀

  low-id : ∀ p z q → dot (diff z p) (diff q p) ≡ norm² (diff z p) + dot (diff z p) (diff q z)
  low-id (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) = go p₁ p₂ z₁ z₂ q₁ q₂
    where
    go : ∀ p₁ p₂ z₁ z₂ q₁ q₂ →
      (z₁ - p₁) * (q₁ - p₁) + (z₂ - p₂) * (q₂ - p₂)
      ≡ ((z₁ - p₁) * (z₁ - p₁) + (z₂ - p₂) * (z₂ - p₂)) + ((z₁ - p₁) * (q₁ - z₁) + (z₂ - p₂) * (q₂ - z₂))
    go = solve-∀

  high-id : ∀ p z q → dot (diff z p) (diff q p) + (norm² (diff q z) + dot (diff z p) (diff q z)) ≡ norm² (diff q p)
  high-id (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) = go p₁ p₂ z₁ z₂ q₁ q₂
    where
    go : ∀ p₁ p₂ z₁ z₂ q₁ q₂ →
      ((z₁ - p₁) * (q₁ - p₁) + (z₂ - p₂) * (q₂ - p₂))
      + (((q₁ - z₁) * (q₁ - z₁) + (q₂ - z₂) * (q₂ - z₂)) + ((z₁ - p₁) * (q₁ - z₁) + (z₂ - p₂) * (q₂ - z₂)))
      ≡ (q₁ - p₁) * (q₁ - p₁) + (q₂ - p₂) * (q₂ - p₂)
    go = solve-∀

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  ≤-add-nn : ∀ {a b} → 0ℚ ≤ b → a ≤ a + b
  ≤-add-nn {a} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a h)

  sumsq-zero : ∀ x y → x * x + y * y ≡ 0ℚ → x ≡ 0ℚ × y ≡ 0ℚ
  sumsq-zero x y h = sq0 x (Q.≤-antisym (Q.≤-trans (≤-add-nn (square-nonneg y)) (Q.≤-reflexive h)) (square-nonneg x))
                   , sq0 y (Q.≤-antisym (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ _))) (Q.+-monoˡ-≤ _ (square-nonneg x))) (Q.≤-reflexive h)) (square-nonneg y))
    where
    open import Arithmetic.CauchySchwarz using (square-zero)
    sq0 : ∀ t → t * t ≡ 0ℚ → t ≡ 0ℚ
    sq0 = square-zero

  norm²≡0 : ∀ v → norm² v ≡ 0ℚ → v ≡ (0ℚ , 0ℚ)
  norm²≡0 (x , y) h with sumsq-zero x y h
  ... | refl , refl = refl

  -- the nondegenerate case
  proper : ∀ p z q → 0ℚ < norm² (diff q p) → cross (diff z p) (diff q z) ≡ 0ℚ →
    0ℚ ≤ dot (diff z p) (diff q z) → Seg p q z
  proper p z q 0<n h D = between p q z 0<n orient0 low high
    where
    orient0 : orient p q z ≡ 0ℚ
    orient0 = trans (sym (Q.+-identityʳ _)) (trans (cong (orient p q z +_) (sym h)) (orient-id p z q))
    low : 0ℚ ≤ dot (diff z p) (diff q p)
    low = subst (0ℚ ≤_) (sym (low-id p z q)) (nn+ (norm²-nonneg (diff z p)) D)
    high : dot (diff z p) (diff q p) ≤ norm² (diff q p)
    high = subst (dot (diff z p) (diff q p) ≤_) (high-id p z q) (≤-add-nn (nn+ (norm²-nonneg (diff q z)) D))

  -- the degenerate case q = p forces z = p
  degenerate : ∀ p z q → norm² (diff q p) ≡ 0ℚ → 0ℚ ≤ dot (diff z p) (diff q z) → Seg p q z
  degenerate p z q n0 D = subst (Seg p q) (sym zp) (seg-left p q)
    where
    A : ℚ
    A = dot (diff z p) (diff q p)
    B : ℚ
    B = norm² (diff q z) + dot (diff z p) (diff q z)
    0≤A : 0ℚ ≤ A
    0≤A = subst (0ℚ ≤_) (sym (low-id p z q)) (nn+ (norm²-nonneg (diff z p)) D)
    0≤B : 0ℚ ≤ B
    0≤B = nn+ (norm²-nonneg (diff q z)) D
    A≤0 : A ≤ 0ℚ
    A≤0 = Q.≤-trans (≤-add-nn 0≤B) (Q.≤-reflexive (trans (high-id p z q) n0))
    A≡0 : A ≡ 0ℚ
    A≡0 = Q.≤-antisym A≤0 0≤A
    v≤0 : norm² (diff z p) ≤ 0ℚ
    v≤0 = Q.≤-trans (≤-add-nn D) (Q.≤-reflexive (trans (sym (low-id p z q)) A≡0))
    zp : z ≡ p
    zp = diff≡0⇒≡ z p (norm²≡0 (diff z p) (Q.≤-antisym v≤0 (norm²-nonneg (diff z p))))

collinear-seg : ∀ p z q → cross (diff z p) (diff q z) ≡ 0ℚ → 0ℚ ≤ dot (diff z p) (diff q z) → Seg p q z
collinear-seg p z q h D with Q.<-cmp (norm² (diff q p)) 0ℚ
... | tri< n<0 _ _ = ⊥-elim (Q.≤⇒≯ (norm²-nonneg (diff q p)) n<0)
... | tri≈ _ n0 _ = degenerate p z q n0 D
... | tri> _ _ 0<n = proper p z q 0<n h D
