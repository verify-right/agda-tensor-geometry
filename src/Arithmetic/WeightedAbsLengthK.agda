{-# OPTIONS --safe --without-K #-}
-- Weighted-absolute-form lengths with weights in an ordered domain K.
--
--   cabK D e = Σ_{(u,c)∈D} c · ι|⟨u,e⟩|,   c ≥ 0 in K,   u ∈ ℚ²,
--
-- is a length structure over the ordered group of K (Arithmetic.LengthLaws) that is
-- homogeneous for the scaling t ⊙ a = ι t · a of Arithmetic.OrderedDomainLength.
-- The rational facts about |⟨u,·⟩| come from Arithmetic.WeightedAbsLength applied to
-- the one-form list [(u,1)]; only the ring and order laws of K are new.
-- A length is the function itself: `IsLen e a` is a ≡ cabK D e.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
module Arithmetic.WeightedAbsLengthK (K : OrderedDomain) (E : Embedding K) where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.DirectionalWidth using (NonNeg)
open import Arithmetic.DirectionalWidthK K E using (WeightsK; NonNegK; cabK)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.WeightedAbsLength using (cab-neg; cab-zero; cab-triangle; cab-scale)
open import Arithmetic.ZonogonWidth using (cab)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; ∣_∣ to ∣_∣ℚ; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open OrderedDomain K
open Lemmas K
open Embedding E
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open Lengths K E using (group; scaling)

private
  rearr : ∀ a b x y → (a + b) + (x + y) ≡ (a + x) + (b + y)
  rearr = λ a b x y → solve 4 (λ a b x y → ((a :+ b) :+ (x :+ y)) := ((a :+ x) :+ (b :+ y))) refl a b x y

  split : ∀ c p q → c * (p + q) ≡ c * p + c * q
  split = λ c p q → solve 3 (λ c p q → (c :* (p :+ q)) := ((c :* p) :+ (c :* q))) refl c p q

  comb : ∀ t c a s → c * (t * a) + t * s ≡ t * (c * a + s)
  comb = λ t c a s → solve 4 (λ t c a s → ((c :* (t :* a)) :+ (t :* s)) := (t :* ((c :* a) :+ s))) refl t c a s

  mono-mul : ∀ {c x y} → 0# ≤ c → x ≤ y → c * x ≤ c * y
  mono-mul {c} {x} {y} 0≤c x≤y = nonneg-sub (≤-trans (mul⁺ 0≤c (sub-nonneg x≤y)) (≤-reflexive (e c x y)))
    where e : ∀ c x y → c * (y + - x) ≡ c * y + - (c * x)
          e = λ c x y → solve 3 (λ c x y → (c :* (y :+ (:- x))) := ((c :* y) :+ (:- (c :* x)))) refl c x y

  -- One-form facts, from the rational cab of the list [(u,1)].
  one : Point → List (Point × ℚ)
  one u = (u , 1ℚ) ∷ []

  one-eq : ∀ u e → cab (one u) e ≡ ∣ dot u e ∣ℚ
  one-eq u e = trans (cong₂ _+ℚ_ (Q.*-identityˡ ∣ dot u e ∣ℚ) (refl {x = 0ℚ})) (Q.+-identityʳ ∣ dot u e ∣ℚ)

  nn1 : ∀ u → NonNeg (one u)
  nn1 u = Q.nonNegative⁻¹ 1ℚ ∷ []

  abs-neg : ∀ u e → ∣ dot u (neg e) ∣ℚ ≡ ∣ dot u e ∣ℚ
  abs-neg u e = trans (sym (one-eq u (neg e))) (trans (cab-neg (one u) e) (one-eq u e))

  abs-zero : ∀ u → ∣ dot u (0ℚ , 0ℚ) ∣ℚ ≡ 0ℚ
  abs-zero u = trans (sym (one-eq u _)) (cab-zero (one u))

  abs-tri : ∀ u v w → ∣ dot u (add v w) ∣ℚ ≤ℚ ∣ dot u v ∣ℚ +ℚ ∣ dot u w ∣ℚ
  abs-tri u v w = subst₃ (cab-triangle (nn1 u) v w)
    where
    subst₃ : cab (one u) (add v w) ≤ℚ cab (one u) v +ℚ cab (one u) w →
             ∣ dot u (add v w) ∣ℚ ≤ℚ ∣ dot u v ∣ℚ +ℚ ∣ dot u w ∣ℚ
    subst₃ h = Q.≤-trans (Q.≤-reflexive (sym (one-eq u _))) (Q.≤-trans h (Q.≤-reflexive (cong₂ _+ℚ_ (one-eq u v) (one-eq u w))))

  abs-scale : ∀ u {t} → 0ℚ ≤ℚ t → ∀ e → ∣ dot u (scale t e) ∣ℚ ≡ t *ℚ ∣ dot u e ∣ℚ
  abs-scale u {t} 0≤t e = trans (sym (one-eq u _)) (trans (cab-scale (one u) 0≤t e) (cong (t *ℚ_) (one-eq u e)))

  ι-nonneg : ∀ a → 0# ≤ ι ∣ a ∣ℚ
  ι-nonneg a = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (Q.0≤∣p∣ a))

cabK-nonneg : ∀ {D} → NonNegK D → ∀ e → 0# ≤ cabK D e
cabK-nonneg [] e = ≤-refl
cabK-nonneg {(u , c) ∷ D} (0≤c ∷ nd) e = add⁺ (mul⁺ 0≤c (ι-nonneg (dot u e))) (cabK-nonneg nd e)

cabK-neg : ∀ D e → cabK D (neg e) ≡ cabK D e
cabK-neg [] e = refl
cabK-neg ((u , c) ∷ D) e = cong₂ _+_ (cong (c *_) (cong ι (abs-neg u e))) (cabK-neg D e)

cabK-zero : ∀ D → cabK D (0ℚ , 0ℚ) ≡ 0#
cabK-zero [] = refl
cabK-zero ((u , c) ∷ D) =
  trans (cong₂ _+_ (trans (cong (c *_) (trans (cong ι (abs-zero u)) ι-0)) (*-zeroʳ c)) (cabK-zero D)) (+-identityˡ 0#)

cabK-triangle : ∀ {D} → NonNegK D → ∀ v w → cabK D (add v w) ≤ cabK D v + cabK D w
cabK-triangle [] v w = ≤-reflexive (sym (+-identityˡ 0#))
cabK-triangle {(u , c) ∷ D} (0≤c ∷ nd) v w =
  ≤-trans (+-mono-≤ hd (cabK-triangle nd v w))
          (≤-reflexive (rearr (c * ι ∣ dot u v ∣ℚ) (c * ι ∣ dot u w ∣ℚ) (cabK D v) (cabK D w)))
  where
  hd : c * ι ∣ dot u (add v w) ∣ℚ ≤ c * ι ∣ dot u v ∣ℚ + c * ι ∣ dot u w ∣ℚ
  hd = ≤-trans (mono-mul 0≤c (≤-trans (ι-≤ (abs-tri u v w)) (≤-reflexive (ι-+ _ _)))) (≤-reflexive (split c _ _))

cabK-scale : ∀ D {t} → 0ℚ ≤ℚ t → ∀ e → cabK D (scale t e) ≡ ι t * cabK D e
cabK-scale [] {t} 0≤t e = sym (*-zeroʳ (ι t))
cabK-scale ((u , c) ∷ D) {t} 0≤t e =
  trans (cong₂ _+_ (cong (c *_) (trans (cong ι (abs-scale u 0≤t e)) (ι-* t _))) (cabK-scale D 0≤t e))
        (comb (ι t) c (ι ∣ dot u e ∣ℚ) (cabK D e))

cabKLaws : ∀ {D} → NonNegK D → LengthLaws group
cabKLaws {D} nd = record
  { IsLen = λ e a → a ≡ cabK D e
  ; len-nonneg = λ { {e} refl → cabK-nonneg nd e }
  ; len-unique = λ { refl refl → refl }
  ; len-zero = sym (cabK-zero D)
  ; len-neg = λ { {e} refl → sym (cabK-neg D e) }
  ; len-triangle = λ { {v} {w} refl refl refl → cabK-triangle nd v w }
  }

cabK-homogeneous : ∀ {D} (nd : NonNegK D) → Homogeneous group (cabKLaws nd) scaling
cabK-homogeneous {D} nd = record { scale-len = λ { {t} {e} 0≤t refl → sym (cabK-scale D 0≤t e) } }
