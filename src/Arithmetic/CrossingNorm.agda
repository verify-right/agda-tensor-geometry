{-# OPTIONS --safe --without-K #-}
-- A single list of midpoint forms evaluates the lengths of any finite
-- list of rational plane vectors exactly. The subdivision may include
-- arbitrary extra crossings.
module Arithmetic.CrossingNorm where

open import Arithmetic.CrossingMesh
open import Arithmetic.CrossingIntegral
open import Arithmetic.ConvexSplit using (Point; scale; add)
open import Arithmetic.RationalSquareOrder using (mul⁺; add⁺)
open import Data.Integer.Base using () renaming (+_ to +ℤ_)
open import Data.Rational.Base using
  (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; -_; _*_; _/_; 1/_; _≤_; ∣_∣; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym)
open import Relation.Nullary.Decidable.Core using (yes; no)

Sky : Set
Sky = Mesh (- ½) ½

vertical : ℚ
vertical = +ℤ 3 / 4

projection : Point → ℚ → ℚ
projection (x , y) u = x + u * y

private
  data Direction (p : Point) : Set where
    constant : (∀ u → projection p u ≡ proj₁ p) → Direction p
    tilted : (c : ℚ) → (∀ u → projection p u ≡ proj₂ p * (u - c)) → Direction p

  direction : ∀ p → Direction p
  direction (x , y) with y Q.≟ 0ℚ
  ... | yes eq = constant λ u → trans (cong (x +_) (trans (cong (u *_) eq) (Q.*-zeroʳ u)))
                                    (Q.+-identityʳ x)
  ... | no ne = tilted (- (x * r)) line
    where
    r = (1/ y) {{≢-nonZero ne}}
    factor : ∀ x y r u → x * (y * r) + u * y ≡ y * (u - (- (x * r)))
    factor = solve-∀
    line : ∀ u → x + u * y ≡ y * (u - (- (x * r)))
    line u = trans (cong (_+ u * y)
      (trans (sym (Q.*-identityʳ x)) (cong (x *_) (sym (Q.*-inverseʳ y {{≢-nonZero ne}})))))
      (factor x y r u)

  knot : ∀ {p} → Direction p → ℚ
  knot (constant _) = 0ℚ
  knot (tilted c _) = c

cross : Point → ℚ
cross p = knot (direction p)

-- Every interval is evaluated at its midpoint, with mass its length.
sample : Sky → Point → ℚ
sample t p = vertical * ∣ proj₂ p ∣ + area t (λ u → ∣ projection p u ∣)

private
  integral : ∀ {p} → Direction p → ℚ
  integral {p} (constant _) = ∣ proj₁ p ∣
  integral {p} (tilted c _) =
    ∣ proj₂ p ∣ * (antiderivative c ½ - antiderivative c (- ½))

  exact : ∀ (t : Sky) p (d : Direction p) → Covers (knot d) t →
    area t (λ u → ∣ projection p u ∣) ≡ integral d
  exact t p (constant line) _ = trans (area-cong t (λ u → cong ∣_∣ (line u)))
    (trans (area-constant t ∣ proj₁ p ∣) (Q.*-identityˡ ∣ proj₁ p ∣))
  exact t p (tilted c line) cover = trans (area-cong t
    (λ u → trans (cong ∣_∣ (line u)) (Q.∣p*q∣≡∣p∣*∣q∣ (proj₂ p) (u - c))))
    (trans (area-scale t ∣ proj₂ p ∣ (λ u → ∣ u - c ∣))
      (cong (∣ proj₂ p ∣ *_) (distance-area t c cover)))

norm : Point → ℚ
norm p = vertical * ∣ proj₂ p ∣ + integral (direction p)

sample-exact : ∀ t p → Covers (cross p) t → sample t p ≡ norm p
sample-exact t p h = cong (vertical * ∣ proj₂ p ∣ +_) (exact t p (direction p) h)

private
  ordered-half : - ½ ≤ ½
  ordered-half = Q.≤-trans (Q.nonPositive⁻¹ (- ½)) (Q.nonNegative⁻¹ ½)

sky : List Point → Sky
sky ps = partition ordered-half (map cross ps)

covered : ∀ {p ps} → p ∈ ps → Covers (cross p) (sky ps)
covered h = covers ordered-half (∈-map⁺ cross h)

joint : ∀ {p ps} → p ∈ ps → sample (sky ps) p ≡ norm p
joint {p} {ps} h = sample-exact (sky ps) p (covered h)

sample⁺ : ∀ t p → 0ℚ ≤ sample t p
sample⁺ t p = add⁺ (mul⁺ (Q.nonNegative⁻¹ vertical) (Q.0≤∣p∣ (proj₂ p)))
  (area⁺ t (λ u → Q.0≤∣p∣ (projection p u)))

norm⁺ : ∀ p → 0ℚ ≤ norm p
norm⁺ p = Q.≤-trans (sample⁺ (sky (p ∷ [])) p)
  (Q.≤-reflexive (joint {ps = p ∷ []} (here refl)))

project-add : ∀ p q u → projection (add p q) u ≡ projection p u + projection q u
project-add (x , y) (z , w) u = go x y z w u
  where
  go : ∀ x y z w u → x + z + u * (y + w) ≡ x + u * y + (z + u * w)
  go = solve-∀

project-scale : ∀ k p u → projection (scale k p) u ≡ k * projection p u
project-scale k (x , y) u = go k x y u
  where
  go : ∀ k x y u → k * x + u * (k * y) ≡ k * (x + u * y)
  go = solve-∀

sample-triangle : ∀ t p q → sample t (add p q) ≤ sample t p + sample t q
sample-triangle t p q = Q.≤-trans (Q.+-mono-≤ first second)
  (Q.≤-reflexive (shuffle vertical ∣ proj₂ p ∣ ∣ proj₂ q ∣ (area t (f p)) (area t (f q))))
  where
  f = λ v u → ∣ projection v u ∣
  first : vertical * ∣ proj₂ (add p q) ∣ ≤ vertical * (∣ proj₂ p ∣ + ∣ proj₂ q ∣)
  first = Q.*-monoˡ-≤-nonNeg vertical (Q.∣p+q∣≤∣p∣+∣q∣ (proj₂ p) (proj₂ q))
  second : area t (f (add p q)) ≤ area t (f p) + area t (f q)
  second = Q.≤-trans (area-mono t {f (add p q)} {λ u → f p u + f q u}
    (λ u → Q.≤-trans (Q.≤-reflexive (cong ∣_∣ (project-add p q u)))
      (Q.∣p+q∣≤∣p∣+∣q∣ (projection p u) (projection q u))))
    (Q.≤-reflexive (area-add t (f p) (f q)))
  shuffle : ∀ c a b x y → c * (a + b) + (x + y) ≡ c * a + x + (c * b + y)
  shuffle = solve-∀

sample-scale : ∀ t k p → sample t (scale k p) ≡ ∣ k ∣ * sample t p
sample-scale t k p = trans (cong₂ _+_ (cong (vertical *_) (Q.∣p*q∣≡∣p∣*∣q∣ k (proj₂ p)))
  (trans (area-cong t {λ u → ∣ projection (scale k p) u ∣} {λ u → ∣ k ∣ * f u}
    (λ u → trans (cong ∣_∣ (project-scale k p u)) (Q.∣p*q∣≡∣p∣*∣q∣ k (projection p u))))
    (area-scale t ∣ k ∣ f)))
  (step vertical ∣ k ∣ ∣ proj₂ p ∣ (area t f))
  where
  f = λ u → ∣ projection p u ∣
  step : ∀ c k y z → c * (k * y) + k * z ≡ k * (c * y + z)
  step = solve-∀

-- Put all compared vectors on one mesh before using pointwise laws.
triangle : ∀ p q → norm (add p q) ≤ norm p + norm q
triangle p q = Q.≤-trans (Q.≤-reflexive (sym (joint {ps = vs} (here refl))))
  (Q.≤-trans (sample-triangle (sky vs) p q)
    (Q.≤-reflexive (cong₂ _+_ (joint {ps = vs} (there (here refl)))
       (joint {ps = vs} (there (there (here refl)))))))
  where vs = add p q ∷ p ∷ q ∷ []

homogeneous : ∀ k p → norm (scale k p) ≡ ∣ k ∣ * norm p
homogeneous k p = trans (sym (joint {ps = vs} (here refl)))
  (trans (sample-scale (sky vs) k p) (cong (∣ k ∣ *_) (joint {ps = vs} (there (here refl)))))
  where vs = scale k p ∷ p ∷ []
