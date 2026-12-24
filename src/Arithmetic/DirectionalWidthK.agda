{-# OPTIONS --safe --without-K #-}
-- Directional width with weights in an ordered domain K.
--
--   wDirK D A = Σ_{(u,c)∈D} c · ι(wid u A),   c ≥ 0 in K,
--
-- where the directions u and the points of A stay rational and ι : ℚ → K is an
-- `Embedding` (monotone ring homomorphism). Every law of Arithmetic.DirectionalWidth
-- (hull invariance, point, monotone, submodular, grows) and the edge-sum formula of
-- Arithmetic.ZonogonWidth carry over: the rational identity is proved over ℚ first and
-- ι is applied afterwards; the weights enter only through ring laws and c ≥ 0.
-- With K = Rad (Arithmetic.RadicalUnion) the weights can be algebraic numbers such as √2.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
module Arithmetic.DirectionalWidthK (K : OrderedDomain)
  (E : Embedding K) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidth using (wid; wid-hull; wid-point; wid-mono; wid-sub)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Arithmetic.ProjectionChain using (edges; vertices; dot)
open import Arithmetic.ZonogonWidth using (wid-vertices)
open import Arithmetic.ChainSpread using (absSum)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _≤_ to _≤ℚ_; ∣_∣ to ∣_∣ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open OrderedDomain K
open Lemmas K
open Embedding E
open S using (solve; _:+_; _:*_; :-_; _:=_; con)

WeightsK : Set
WeightsK = List (Point × Carrier)

NonNegK : WeightsK → Set
NonNegK = All (λ d → 0# ≤ proj₂ d)

wDirK : WeightsK → List Point → Carrier
wDirK [] A = 0#
wDirK ((u , c) ∷ D) A = c * ι (wid u A) + wDirK D A

-- Per-edge cost and list sum.
cabK : WeightsK → Point → Carrier
cabK [] e = 0#
cabK ((u , c) ∷ D) e = c * ι ∣ dot u e ∣ℚ + cabK D e

sumK : List Carrier → Carrier
sumK [] = 0#
sumK (a ∷ as) = a + sumK as

private
  rearr : ∀ a b x y → (a + b) + (x + y) ≡ (a + x) + (b + y)
  rearr = λ a b x y → solve 4 (λ a b x y → ((a :+ b) :+ (x :+ y)) := ((a :+ x) :+ (b :+ y))) refl a b x y

  split : ∀ c p q → c * (p + q) ≡ c * p + c * q
  split = λ c p q → solve 3 (λ c p q → (c :* (p :+ q)) := ((c :* p) :+ (c :* q))) refl c p q

  comb : ∀ h c a s → c * (h * a) + h * s ≡ h * (c * a + s)
  comb = λ h c a s → solve 4 (λ h c a s → ((c :* (h :* a)) :+ (h :* s)) := (h :* ((c :* a) :+ s))) refl h c a s

  mono-mul : ∀ {c x y} → 0# ≤ c → x ≤ y → c * x ≤ c * y
  mono-mul {c} {x} {y} 0≤c x≤y = nonneg-sub (≤-trans (mul⁺ 0≤c (sub-nonneg x≤y)) (≤-reflexive (e c x y)))
    where e : ∀ c x y → c * (y + - x) ≡ c * y + - (c * x)
          e = λ c x y → solve 3 (λ c x y → (c :* (y :+ (:- x))) := ((c :* y) :+ (:- (c :* x)))) refl c x y

  ≤-cast : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x′ ≤ y′ → x ≤ y
  ≤-cast refl refl h = h

  -- c·p + c·q ≤ c·r + c·s from p + q ≤ r + s.
  head : ∀ {c p q r s} → 0# ≤ c → p + q ≤ r + s → c * p + c * q ≤ c * r + c * s
  head 0≤c h = ≤-cast (sym (split _ _ _)) (sym (split _ _ _)) (mono-mul 0≤c h)

  ι-wid-add : ∀ {a b c d} → a +ℚ b ≤ℚ c +ℚ d → ι a + ι b ≤ ι c + ι d
  ι-wid-add h = ≤-cast (sym (ι-+ _ _)) (sym (ι-+ _ _)) (ι-≤ h)

wDirK-hull : ∀ D {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wDirK D A ≡ wDirK D B
wDirK-hull [] _ _ = refl
wDirK-hull ((u , c) ∷ D) AB BA = cong₂ _+_ (cong (c *_) (cong ι (wid-hull u AB BA))) (wDirK-hull D AB BA)

wDirK-point : ∀ D x → wDirK D (x ∷ []) ≡ 0#
wDirK-point [] x = refl
wDirK-point ((u , c) ∷ D) x =
  trans (cong₂ _+_ (trans (cong (c *_) (trans (cong ι (wid-point u x)) ι-0)) (*-zeroʳ c)) (wDirK-point D x)) (+-identityˡ 0#)

wDirK-[] : ∀ D → wDirK D [] ≡ 0#
wDirK-[] [] = refl
wDirK-[] ((u , c) ∷ D) =
  trans (cong₂ _+_ (trans (cong (c *_) (trans (cong ι (Q.+-identityˡ 0ℚ)) ι-0)) (*-zeroʳ c)) (wDirK-[] D)) (+-identityˡ 0#)

wDirK-mono : ∀ {D} → NonNegK D → ∀ {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wDirK D A ≤ wDirK D B
wDirK-mono [] x∈A AB = ≤-refl
wDirK-mono {(u , c) ∷ D} (0≤c ∷ nd) x∈A AB = +-mono-≤ (mono-mul 0≤c (ι-≤ (wid-mono u x∈A AB))) (wDirK-mono nd x∈A AB)

wDirK-sub : ∀ {D} → NonNegK D → ∀ {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wDirK D (A ++ B) + wDirK D I ≤ wDirK D A + wDirK D B
wDirK-sub [] x∈I IA IB = ≤-refl
wDirK-sub {(u , c) ∷ D} (0≤c ∷ nd) {A} {B} {I} x∈I IA IB =
  ≤-cast (rearr (c * ι (wid u (A ++ B))) (wDirK D (A ++ B)) (c * ι (wid u I)) (wDirK D I))
         (rearr (c * ι (wid u A)) (wDirK D A) (c * ι (wid u B)) (wDirK D B))
         (+-mono-≤ (head 0≤c (ι-wid-add (wid-sub u x∈I IA IB))) (wDirK-sub nd x∈I IA IB))

wDirK-add : ∀ {D} → NonNegK D → ∀ x A → wDirK D A ≤ wDirK D (x ∷ A)
wDirK-add {D} nd x [] = ≤-reflexive (trans (wDirK-[] D) (sym (wDirK-point D x)))
wDirK-add nd x (y ∷ A) = wDirK-mono nd (here′ y A) there′
  where open import Data.List.Relation.Unary.Any using (here; there)
        here′ : ∀ y A → y ∈ (y ∷ A)
        here′ y A = here refl
        there′ : ∀ {p} → p ∈ (y ∷ A) → p ∈ (x ∷ y ∷ A)
        there′ = there

------------------------------------------------------------------------
-- Edge sum

ι-absSum : ∀ u es → ι (absSum (map (dot u) es)) ≡ sumK (map (λ e → ι ∣ dot u e ∣ℚ) es)
ι-absSum u [] = ι-0
ι-absSum u (e ∷ es) = trans (ι-+ _ _) (cong₂ _+_ refl (ι-absSum u es))

sum-cabK-nil : ∀ es → sumK (map (cabK []) es) ≡ 0#
sum-cabK-nil [] = refl
sum-cabK-nil (e ∷ es) = trans (+-identityˡ _) (sum-cabK-nil es)

sum-cabK : ∀ c u D es → sumK (map (cabK ((u , c) ∷ D)) es) ≡ c * sumK (map (λ e → ι ∣ dot u e ∣ℚ) es) + sumK (map (cabK D) es)
sum-cabK c u D [] = sym (trans (cong₂ _+_ (*-zeroʳ c) refl) (+-identityˡ 0#))
sum-cabK c u D (e ∷ es) =
  trans (cong ((c * ι ∣ dot u e ∣ℚ + cabK D e) +_) (sum-cabK c u D es))
  (trans (rearr (c * ι ∣ dot u e ∣ℚ) (cabK D e) (c * sumK (map (λ e → ι ∣ dot u e ∣ℚ) es)) (sumK (map (cabK D) es)))
         (cong₂ _+_ (sym (split c _ _)) refl))

-- Cauchy–zonogon identity with weights in K.
wDirK-vertices : ∀ D P p → wDirK D (vertices p (edges P)) ≡ ι ½ * sumK (map (cabK D) (edges P))
wDirK-vertices [] P p = sym (trans (cong (ι ½ *_) (sum-cabK-nil (edges P))) (*-zeroʳ (ι ½)))
wDirK-vertices ((u , c) ∷ D) P p =
  trans (cong₂ _+_ (cong (c *_) (trans (cong ι (wid-vertices P p u)) (trans (ι-* ½ _) (cong (ι ½ *_) (ι-absSum u (edges P))))))
                   (wDirK-vertices D P p))
  (trans (comb (ι ½) c (sumK (map (λ e → ι ∣ dot u e ∣ℚ) (edges P))) (sumK (map (cabK D) (edges P))))
         (cong (ι ½ *_) (sym (sum-cabK c u D (edges P)))))
