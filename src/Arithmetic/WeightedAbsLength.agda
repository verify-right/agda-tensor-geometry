{-# OPTIONS --safe --without-K #-}
-- Lengths that are finite weighted sums of absolute linear forms.
--
--   cab D e = Σ_{(u,c) ∈ D} c · |⟨u,e⟩|,   c ≥ 0   (Arithmetic.ZonogonWidth.cab).
--
-- For nonnegative weights `cab D` is a norm-like length on ℚ²: it satisfies the laws of
-- Arithmetic.LengthLaws (nonnegativity, uniqueness, zero, negation, Minkowski) and is
-- homogeneous under nonnegative scaling (Arithmetic.LengthHomogeneity). Examples:
-- ℓ¹ is D = [((1,0),1), ((0,1),1)] and ℓ^∞ is D = [((1,1),½), ((1,−1),½)].
-- (ℓ¹ = Arithmetic.L1Length.ℓ¹ pointwise; ℓ^∞ is |x|⊔|y| = ½|x+y| + ½|x−y|.)
-- The length is a function, so `IsLen e a` is the equation a ≡ cab D e.
module Arithmetic.WeightedAbsLength where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.DirectionalWidth using (Weights; NonNeg)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.SupportFunction using (dot)
open import Arithmetic.ZonogonWidth using (cab)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; ∣_∣; -_; _≤_; nonNegative; 1ℚ)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  nn : ∀ {c} → 0ℚ ≤ c → ∀ {x y} → x ≤ y → c * x ≤ c * y
  nn {c} 0≤c = Q.*-monoˡ-≤-nonNeg c {{nonNegative 0≤c}}

  dot-add : ∀ u v w → dot u (add v w) ≡ dot u v + dot u w
  dot-add (a , b) (x , y) (z , w) = go a b x y z w
    where go : ∀ a b x y z w → a * (x + z) + b * (y + w) ≡ (a * x + b * y) + (a * z + b * w)
          go = solve-∀

  dot-neg : ∀ u v → dot u (neg v) ≡ - dot u v
  dot-neg (a , b) (x , y) = go a b x y
    where go : ∀ a b x y → a * (- x) + b * (- y) ≡ - (a * x + b * y)
          go = solve-∀

  dot-scale : ∀ u t v → dot u (scale t v) ≡ t * dot u v
  dot-scale (a , b) t (x , y) = go a b t x y
    where go : ∀ a b t x y → a * (t * x) + b * (t * y) ≡ t * (a * x + b * y)
          go = solve-∀

  dot-zero : ∀ u → dot u (0ℚ , 0ℚ) ≡ 0ℚ
  dot-zero (a , b) = go a b
    where go : ∀ a b → a * 0ℚ + b * 0ℚ ≡ 0ℚ
          go = solve-∀

  rearr : ∀ a b x y → (a + b) + (x + y) ≡ (a + x) + (b + y)
  rearr = solve-∀

  comb : ∀ t c a s → c * (t * a) + t * s ≡ t * (c * a + s)
  comb = solve-∀

cab-nonneg : ∀ {D} → NonNeg D → ∀ e → 0ℚ ≤ cab D e
cab-nonneg [] e = Q.≤-refl
cab-nonneg {(u , c) ∷ D} (0≤c ∷ nd) e =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ)))
    (Q.+-mono-≤ (Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ c))) (nn 0≤c (Q.0≤∣p∣ (dot u e)))) (cab-nonneg nd e))

cab-neg : ∀ D e → cab D (neg e) ≡ cab D e
cab-neg [] e = refl
cab-neg ((u , c) ∷ D) e = cong₂ _+_ (cong (c *_) (trans (cong ∣_∣ (dot-neg u e)) (Q.∣-p∣≡∣p∣ (dot u e)))) (cab-neg D e)

cab-zero : ∀ D → cab D (0ℚ , 0ℚ) ≡ 0ℚ
cab-zero [] = refl
cab-zero ((u , c) ∷ D) =
  trans (cong₂ _+_ (trans (cong (c *_) (trans (cong ∣_∣ (dot-zero u)) (Q.0≤p⇒∣p∣≡p Q.≤-refl))) (Q.*-zeroʳ c)) (cab-zero D))
        (Q.+-identityˡ 0ℚ)

-- Minkowski inequality.
cab-triangle : ∀ {D} → NonNeg D → ∀ v w → cab D (add v w) ≤ cab D v + cab D w
cab-triangle [] v w = Q.≤-refl
cab-triangle {(u , c) ∷ D} (0≤c ∷ nd) v w =
  Q.≤-trans (Q.+-mono-≤ head (cab-triangle nd v w)) (Q.≤-reflexive (rearr (c * ∣ dot u v ∣) (c * ∣ dot u w ∣) (cab D v) (cab D w)))
  where
  head : c * ∣ dot u (add v w) ∣ ≤ c * ∣ dot u v ∣ + c * ∣ dot u w ∣
  head = Q.≤-trans (nn 0≤c (Q.≤-trans (Q.≤-reflexive (cong ∣_∣ (dot-add u v w))) (Q.∣p+q∣≤∣p∣+∣q∣ (dot u v) (dot u w))))
           (Q.≤-reflexive (Q.*-distribˡ-+ c ∣ dot u v ∣ ∣ dot u w ∣))

-- Homogeneity under scaling by t ≥ 0.
cab-scale : ∀ D {t} → 0ℚ ≤ t → ∀ e → cab D (scale t e) ≡ t * cab D e
cab-scale [] {t} 0≤t e = sym (Q.*-zeroʳ t)
cab-scale ((u , c) ∷ D) {t} 0≤t e =
  trans (cong₂ _+_ (cong (c *_) (trans (cong ∣_∣ (dot-scale u t e))
          (trans (Q.∣p*q∣≡∣p∣*∣q∣ t (dot u e)) (cong (_* ∣ dot u e ∣) (Q.0≤p⇒∣p∣≡p 0≤t))))) (cab-scale D 0≤t e))
        (comb t c ∣ dot u e ∣ (cab D e))

cabLaws : ∀ {D} → NonNeg D → LengthLaws ℚ-group
cabLaws {D} nd = record
  { IsLen = λ e a → a ≡ cab D e
  ; len-nonneg = λ { {e} refl → cab-nonneg nd e }
  ; len-unique = λ { refl refl → refl }
  ; len-zero = sym (cab-zero D)
  ; len-neg = λ { {e} refl → sym (cab-neg D e) }
  ; len-triangle = λ { {v} {w} refl refl refl → cab-triangle nd v w }
  }

cab-homogeneous : ∀ {D} (nd : NonNeg D) → Homogeneous ℚ-group (cabLaws nd) ℚ-scaling
cab-homogeneous {D} nd = record { scale-len = λ { {t} {e} 0≤t refl → sym (cab-scale D 0≤t e) } }

------------------------------------------------------------------------
-- The two instances

D¹ D∞ : Weights
D¹ = ((1ℚ , 0ℚ) , 1ℚ) ∷ ((0ℚ , 1ℚ) , 1ℚ) ∷ []
D∞ = ((1ℚ , 1ℚ) , ½) ∷ ((1ℚ , - 1ℚ) , ½) ∷ []

nn¹ : NonNeg D¹
nn¹ = Q.nonNegative⁻¹ 1ℚ ∷ Q.nonNegative⁻¹ 1ℚ ∷ []

nn∞ : NonNeg D∞
nn∞ = Q.nonNegative⁻¹ ½ ∷ Q.nonNegative⁻¹ ½ ∷ []

-- cab D¹ is the taxicab length.
cab¹ : ∀ x y → cab D¹ (x , y) ≡ ∣ x ∣ + ∣ y ∣
cab¹ x y = trans (cong₂ _+_ (a1 x y) (cong₂ _+_ (a2 x y) refl)) (go ∣ x ∣ ∣ y ∣)
  where
  a1 : ∀ x y → 1ℚ * ∣ 1ℚ * x + 0ℚ * y ∣ ≡ ∣ x ∣
  a1 x y = trans (Q.*-identityˡ _) (cong ∣_∣ (solve-∀′ x y))
    where solve-∀′ : ∀ x y → 1ℚ * x + 0ℚ * y ≡ x
          solve-∀′ = solve-∀
  a2 : ∀ x y → 1ℚ * ∣ 0ℚ * x + 1ℚ * y ∣ ≡ ∣ y ∣
  a2 x y = trans (Q.*-identityˡ _) (cong ∣_∣ (s x y))
    where s : ∀ x y → 0ℚ * x + 1ℚ * y ≡ y
          s = solve-∀
  go : ∀ a b → a + (b + 0ℚ) ≡ a + b
  go a b = cong (a +_) (Q.+-identityʳ b)
