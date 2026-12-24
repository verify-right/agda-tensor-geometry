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
open import Arithmetic.PolygonWidthIdentity using (½)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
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

WeightsD : Set
WeightsD = List (Dir × Carrier)

NonNegD : WeightsD → Set
NonNegD = All (λ d → 0# ≤ proj₂ d)

wDirD : WeightsD → List Point → Carrier
wDirD [] A = 0#
wDirD ((u , c) ∷ D) A = c * wid u A + wDirD D A

cabD : WeightsD → Point → Carrier
cabD [] e = 0#
cabD ((u , c) ∷ D) e = c * ∣ dotP u e ∣ + cabD D e

private
  rearr : ∀ a b x y → (a + b) + (x + y) ≡ (a + x) + (b + y)
  rearr = λ a b x y → solve 4 (λ a b x y → ((a :+ b) :+ (x :+ y)) := ((a :+ x) :+ (b :+ y))) refl a b x y

  split : ∀ c p q → c * (p + q) ≡ c * p + c * q
  split = λ c p q → solve 3 (λ c p q → (c :* (p :+ q)) := ((c :* p) :+ (c :* q))) refl c p q

  comb′ : ∀ h c a s → c * (h * a) + h * s ≡ h * (c * a + s)
  comb′ = λ h c a s → solve 4 (λ h c a s → ((c :* (h :* a)) :+ (h :* s)) := (h :* ((c :* a) :+ s))) refl h c a s

  ≤-cast′ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x′ ≤ y′ → x ≤ y
  ≤-cast′ refl refl h = h

  head : ∀ {c p q r s} → 0# ≤ c → p + q ≤ r + s → c * p + c * q ≤ c * r + c * s
  head 0≤c h = ≤-cast′ (sym (split _ _ _)) (sym (split _ _ _)) (*-monoˡ-≤-nonneg _ 0≤c h)

wDirD-hull : ∀ D {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wDirD D A ≡ wDirD D B
wDirD-hull [] _ _ = refl
wDirD-hull ((u , c) ∷ D) AB BA = cong₂ _+_ (cong (c *_) (wid-hull u AB BA)) (wDirD-hull D AB BA)

wDirD-[] : ∀ D → wDirD D [] ≡ 0#
wDirD-[] [] = refl
wDirD-[] ((u , c) ∷ D) = trans (cong₂ _+_ (trans (cong (c *_) (+-identityˡ 0#)) (*-zeroʳ c)) (wDirD-[] D)) (+-identityˡ 0#)

wDirD-point : ∀ D x → wDirD D (x ∷ []) ≡ 0#
wDirD-point [] x = refl
wDirD-point ((u , c) ∷ D) x = trans (cong₂ _+_ (trans (cong (c *_) (wid-point u x)) (*-zeroʳ c)) (wDirD-point D x)) (+-identityˡ 0#)

wDirD-mono : ∀ {D} → NonNegD D → ∀ {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wDirD D A ≤ wDirD D B
wDirD-mono [] x∈A AB = ≤-refl
wDirD-mono {(u , c) ∷ D} (0≤c ∷ nd) x∈A AB = +-mono-≤ (*-monoˡ-≤-nonneg c 0≤c (wid-mono u x∈A AB)) (wDirD-mono nd x∈A AB)

wDirD-sub : ∀ {D} → NonNegD D → ∀ {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wDirD D (A ++ B) + wDirD D I ≤ wDirD D A + wDirD D B
wDirD-sub [] x∈I IA IB = ≤-refl
wDirD-sub {(u , c) ∷ D} (0≤c ∷ nd) {A} {B} {I} x∈I IA IB =
  ≤-cast′ (rearr (c * wid u (A ++ B)) (wDirD D (A ++ B)) (c * wid u I) (wDirD D I))
          (rearr (c * wid u A) (wDirD D A) (c * wid u B) (wDirD D B))
          (+-mono-≤ (head 0≤c (wid-sub u x∈I IA IB)) (wDirD-sub nd x∈I IA IB))

------------------------------------------------------------------------
-- Edge sum

sumD-nil : ∀ es → C.sumK (map (cabD []) es) ≡ 0#
sumD-nil [] = refl
sumD-nil (e ∷ es) = trans (+-identityˡ _) (sumD-nil es)

sum-cabD : ∀ c u D es → C.sumK (map (cabD ((u , c) ∷ D)) es) ≡ c * C.sumK (map (λ e → ∣ dotP u e ∣) es) + C.sumK (map (cabD D) es)
sum-cabD c u D [] = sym (trans (cong₂ _+_ (*-zeroʳ c) refl) (+-identityˡ 0#))
sum-cabD c u D (e ∷ es) =
  trans (cong (λ t → (c * ∣ dotP u e ∣ + cabD D e) + t) (sum-cabD c u D es))
  (trans (rearr (c * ∣ dotP u e ∣) (cabD D e) (c * C.sumK (map (λ e → ∣ dotP u e ∣) es)) (C.sumK (map (cabD D) es)))
         (cong₂ _+_ (sym (split c _ _)) refl))

wDirD-vertices : ∀ D (Pg : R.Polygon) p → wDirD D (R.vertices p (R.edges Pg)) ≡ ι ½ * C.sumK (map (cabD D) (R.edges Pg))
wDirD-vertices [] Pg p = sym (trans (cong (ι ½ *_) (sumD-nil (R.edges Pg))) (*-zeroʳ (ι ½)))
wDirD-vertices ((u , c) ∷ D) Pg p =
  trans (cong₂ _+_ (cong (c *_) (wid-vertices Pg p u)) (wDirD-vertices D Pg p))
  (trans (comb′ (ι ½) c (C.sumK (map (λ e → ∣ dotP u e ∣) (R.edges Pg))) (C.sumK (map (cabD D) (R.edges Pg))))
         (cong (ι ½ *_) (sym (sum-cabD c u D (R.edges Pg)))))
