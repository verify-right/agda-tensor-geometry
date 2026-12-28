{-# OPTIONS --safe --without-K #-}
-- Directional width with weights in an ordered domain K.
--
--   wDirK D A = Σ_{(u,c)∈D} c · ι(wid u A),   c ≥ 0 in K,
--
-- where the directions u and the points of A stay rational and ι : ℚ → K is an
-- `Embedding` (monotone ring homomorphism). Every law of Arithmetic.DirectionalWidth
-- (hull invariance, point, monotone, submodular, grows) and the edge-sum formula of
-- Arithmetic.ZonogonWidth carry over: the rational identity is proved over ℚ first and
-- ι is applied afterwards; the weights enter only through Arithmetic.WeightedSum.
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
import Arithmetic.WeightedSum as WeightedSum
open import Data.List.Base using (List; []; _∷_; _++_; map; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base as ℚ using (0ℚ) renaming (∣_∣ to ∣_∣ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)

open OrderedDomain K
open Lemmas K
open Embedding E

open WeightedSum K {Point} public using () renaming (Weights to WeightsK; NonNeg to NonNegK)
open WeightedSum K {Point} hiding (Weights; NonNeg)

wDirK : WeightsK → List Point → Carrier
wDirK D A = weighted D (λ u → ι (wid u A))

-- Cost of one edge.
cabK : WeightsK → Point → Carrier
cabK D e = weighted D (λ u → ι ∣ dot u e ∣ℚ)

wDirK-hull : ∀ D {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wDirK D A ≡ wDirK D B
wDirK-hull D AB BA = weighted-cong D λ u → cong ι (wid-hull u AB BA)

wDirK-point : ∀ D x → wDirK D (x ∷ []) ≡ 0#
wDirK-point D x = weighted-zero D λ u → trans (cong ι (wid-point u x)) ι-0

wDirK-[] : ∀ D → wDirK D [] ≡ 0#
wDirK-[] D = weighted-zero D λ _ → trans (cong ι (Q.+-identityˡ 0ℚ)) ι-0

wDirK-mono : ∀ {D} → NonNegK D → ∀ {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wDirK D A ≤ wDirK D B
wDirK-mono nd x∈A AB = weighted-mono nd λ u → ι-≤ (wid-mono u x∈A AB)

wDirK-sub : ∀ {D} → NonNegK D → ∀ {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wDirK D (A ++ B) + wDirK D I ≤ wDirK D A + wDirK D B
wDirK-sub nd x∈I IA IB = weighted-mono₂ nd λ u → subst₂ _≤_ (ι-+ _ _) (ι-+ _ _) (ι-≤ (wid-sub u x∈I IA IB))

wDirK-add : ∀ {D} → NonNegK D → ∀ x A → wDirK D A ≤ wDirK D (x ∷ A)
wDirK-add {D} nd x []      = ≤-reflexive (trans (wDirK-[] D) (sym (wDirK-point D x)))
wDirK-add     nd x (y ∷ A) = wDirK-mono nd {y ∷ A} {x ∷ y ∷ A} (here refl) there

------------------------------------------------------------------------
-- Edge sum

ι-absSum : ∀ u es → ι (absSum (map (dot u) es)) ≡ foldr _+_ 0# (map (λ e → ι ∣ dot u e ∣ℚ) es)
ι-absSum u []       = ι-0
ι-absSum u (e ∷ es) = trans (ι-+ _ _) (cong (ι ∣ dot u e ∣ℚ +_) (ι-absSum u es))

-- Cauchy–zonogon identity with weights in K.
wDirK-vertices : ∀ D P p → wDirK D (vertices p (edges P)) ≡ ι ½ * foldr _+_ 0# (map (cabK D) (edges P))
wDirK-vertices D P p = weighted-edges D (ι ½) (λ u e → ι ∣ dot u e ∣ℚ) (edges P) λ u →
  trans (cong ι (wid-vertices P p u)) (trans (ι-* ½ _) (cong (ι ½ *_) (ι-absSum u (edges P))))
