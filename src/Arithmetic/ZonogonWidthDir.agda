{-# OPTIONS --safe --without-K #-}
-- Weighted directional width with directions in K² and weights in K, and its edge-sum formula.
--
--   wDirD D A = Σ_{(u,c)∈D} c · wid u A,           u ∈ K², c ≥ 0 in K
--   cabD D e  = Σ_{(u,c)∈D} c · |⟨u,e⟩|            (per-edge cost)
--
--   wid-vertices    wid u V = ½ Σᵢ |⟨u,eᵢ⟩|              (V = vertices of a rational polygon)
--   wDirD-vertices  wDirD D V = ½ Σᵢ cabD D eᵢ
--
-- Counterpart of Arithmetic.DirectionalWidthK / ZonogonWidth for directions in K². The
-- polygon identity is Arithmetic.ProjectionChainOver.projection-width-twice for the embedded
-- polygon (Arithmetic.ProjectionChainEmbed).
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.OrderedOperations using (standard; Operations; module Laws)
module Arithmetic.ZonogonWidthDir (K : OrderedDomain) (E : Embedding K) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidthDir K E
open import Arithmetic.PlanarHull using (InHull)
import Arithmetic.ChainSpreadOver K (standard K) as C
import Arithmetic.ProjectionChain as R
import Arithmetic.ProjectionChainEmbed K E as Em
import Arithmetic.ProjectionChainOver K (standard K) as P
import Arithmetic.WeightedSum as WeightedSum
open import Arithmetic.PolygonWidthIdentity using (½)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ)
import Data.Integer.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open OrderedDomain K
open Lemmas K
open Embedding E
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open Operations (standard K) using (∣_∣)
private module Q = Laws K (standard K)

private
  head-mem : ∀ p es → p ∈ R.vertices p es
  head-mem p [] = here refl
  head-mem p (_ ∷ es) = here refl

  V≡ : ∀ (P : R.Polygon) p → P.vertices (Em.embedVec p) (P.edges (Em.embed P)) ≡ map Em.embedVec (R.vertices p (R.edges P))
  V≡ Pg p = trans (cong (P.vertices (Em.embedVec p)) (Em.embed-edges Pg)) (Em.embed-vertices p (R.edges Pg))

  to-vert : ∀ Pg p {q} → q ∈ R.vertices p (R.edges Pg) → Em.embedVec q ∈ P.vertices (Em.embedVec p) (P.edges (Em.embed Pg))
  to-vert Pg p q∈ = subst (Em.embedVec _ ∈_) (sym (V≡ Pg p)) (∈-map⁺ Em.embedVec q∈)

  from-vert : ∀ Pg p {q′} → q′ ∈ P.vertices (Em.embedVec p) (P.edges (Em.embed Pg)) → ∃ λ q → q ∈ R.vertices p (R.edges Pg) × q′ ≡ Em.embedVec q
  from-vert Pg p q′∈ with ∈-map⁻ Em.embedVec (subst (_ ∈_) (V≡ Pg p) q′∈)
  ... | q , q∈ , e = q , q∈ , e

  maxIs : ∀ Pg p u → IsMax u (R.vertices p (R.edges Pg)) (P.maxProj (Em.embed Pg) u (Em.embedVec p))
  maxIs Pg p u = ismax att bd
    where
    att : ∃ λ q → q ∈ R.vertices p (R.edges Pg) × dotP u q ≡ P.maxProj (Em.embed Pg) u (Em.embedVec p)
    att with P.maxProj-attained (Em.embed Pg) u (Em.embedVec p)
    ... | q′ , q′∈ , eq with from-vert Pg p q′∈
    ...   | q , q∈ , refl = q , q∈ , eq
    bd : ∀ {q} → q ∈ R.vertices p (R.edges Pg) → dotP u q ≤ P.maxProj (Em.embed Pg) u (Em.embedVec p)
    bd q∈ = All.lookup (P.maxProj-bound (Em.embed Pg) u (Em.embedVec p)) (to-vert Pg p q∈)

  minIs : ∀ Pg p u → IsMax (negD u) (R.vertices p (R.edges Pg)) (- P.minProj (Em.embed Pg) u (Em.embedVec p))
  minIs Pg p u = ismax att bd
    where
    att : ∃ λ q → q ∈ R.vertices p (R.edges Pg) × dotP (negD u) q ≡ - P.minProj (Em.embed Pg) u (Em.embedVec p)
    att with P.minProj-attained (Em.embed Pg) u (Em.embedVec p)
    ... | q′ , q′∈ , eq with from-vert Pg p q′∈
    ...   | q , q∈ , refl = q , q∈ , trans (dotP-neg u q) (cong -_ eq)
    bd : ∀ {q} → q ∈ R.vertices p (R.edges Pg) → dotP (negD u) q ≤ - P.minProj (Em.embed Pg) u (Em.embedVec p)
    bd {q} q∈ = ≤-trans (≤-reflexive (dotP-neg u q)) (neg-antimono-≤ (All.lookup (P.minProj-bound (Em.embed Pg) u (Em.embedVec p)) (to-vert Pg p q∈)))

  absSum-embed : ∀ u es → C.absSum (map (P.dot u) (map Em.embedVec es)) ≡ C.sumK (map (λ e → ∣ dotP u e ∣) es)
  absSum-embed u [] = refl
  absSum-embed u (e ∷ es) = cong (λ t → ∣ dotP u e ∣ + t) (absSum-embed u es)

  half : ∀ w → ι ½ * (w + w) ≡ w
  half w = trans (solve 3 (λ h w _ → (h :* (w :+ w)) := ((h :+ h) :* w)) refl (ι ½) w 0#)
    (trans (cong (_* w) (trans (sym (ι-+ ½ ½)) (cong ι refl′ ))) (trans (cong (_* w) ι-1) (solve 1 (λ w → (con (ℤ+ 1) :* w) := w) refl w)))
    where refl′ : ℚ._+_ ½ ½ ≡ 1ℚ
          refl′ = refl
          ℤ+ = Data.Integer.Base.+_

-- Width of the vertex list of a rational polygon in a direction u ∈ K².
wid-vertices : ∀ (Pg : R.Polygon) p u →
  wid u (R.vertices p (R.edges Pg)) ≡ ι ½ * C.sumK (map (λ e → ∣ dotP u e ∣) (R.edges Pg))
wid-vertices Pg p u =
  trans (cong₂ _+_ (supp-IsMax (head-mem p (R.edges Pg)) (maxIs Pg p u)) (supp-IsMax (head-mem p (R.edges Pg)) (minIs Pg p u)))
    (sym (trans (cong (ι ½ *_) (trans (sym (absSum-embed u (R.edges Pg)))
                (trans (cong (λ es → C.absSum (map (P.dot u) es)) (sym (Em.embed-edges Pg))) (sym (P.projection-width-twice (Em.embed Pg) u (Em.embedVec p))))))
                (half _)))

------------------------------------------------------------------------
-- Weights

open WeightedSum K {Dir} public using () renaming (Weights to WeightsD; NonNeg to NonNegD)
open WeightedSum K {Dir} hiding (Weights; NonNeg)

wDirD : WeightsD → List Point → Carrier
wDirD D A = weighted D (λ u → wid u A)

cabD : WeightsD → Point → Carrier
cabD D e = weighted D (λ u → ∣ dotP u e ∣)

wDirD-hull : ∀ D {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wDirD D A ≡ wDirD D B
wDirD-hull D AB BA = weighted-cong D λ u → wid-hull u AB BA

wDirD-point : ∀ D x → wDirD D (x ∷ []) ≡ 0#
wDirD-point D x = weighted-zero D λ u → wid-point u x

wDirD-[] : ∀ D → wDirD D [] ≡ 0#
wDirD-[] D = weighted-zero D λ _ → +-identityˡ 0#

wDirD-mono : ∀ {D} → NonNegD D → ∀ {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wDirD D A ≤ wDirD D B
wDirD-mono nd x∈A AB = weighted-mono nd λ u → wid-mono u x∈A AB

wDirD-sub : ∀ {D} → NonNegD D → ∀ {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wDirD D (A ++ B) + wDirD D I ≤ wDirD D A + wDirD D B
wDirD-sub nd x∈I IA IB = weighted-mono₂ nd λ u → wid-sub u x∈I IA IB

wDirD-vertices : ∀ D (Pg : R.Polygon) p → wDirD D (R.vertices p (R.edges Pg)) ≡ ι ½ * C.sumK (map (cabD D) (R.edges Pg))
wDirD-vertices D Pg p = weighted-edges D (ι ½) (λ u e → ∣ dotP u e ∣) (R.edges Pg) (wid-vertices Pg p)
