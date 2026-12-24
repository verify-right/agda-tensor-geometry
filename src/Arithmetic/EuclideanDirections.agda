{-# OPTIONS --safe --without-K #-}
-- The directional-width price is the Euclidean half-perimeter on polygons whose edges
-- are rational multiples of calibrated unit directions.
--
-- Let T be a list of unit vectors t (|t| = 1) and D a weight list (Arithmetic.DirectionalWidth).
-- D is κ-calibrated on T if  cab D t = Σ_{(u,c)∈D} c·|⟨u,t⟩| = κ  for every t ∈ T.
-- An edge e = λ·t, t ∈ T, has Euclidean length |λ|, and cab D (λ·t) = |λ|·κ.
--
-- Theorem `wDir-euclid`. If conv V is the polygon with edges λᵢ·tᵢ (tᵢ ∈ T) and D is
-- κ-calibrated on T, then
--       wDir D V = ½ · κ · Σᵢ |λᵢ|.
-- For κ = 1 this is half the Euclidean perimeter, the quantity wL of Arithmetic.WidthMask.
-- It uses `Arithmetic.ZonogonWidth.wDir-vertices` (Cauchy's formula for polygons) and
-- is exact over ℚ: no length function and no square root occur. For general polygons the
-- edge lengths are irrational, so the hypothesis "edges ∈ ℚ·T" is essential: a unit square
-- rotated by a non-Pythagorean angle has edge directions outside every rational T.
--
-- Whether D with a given T is calibrated is a finite linear system in the weights; the
-- instances for T = {(1,0),(0,1)} and the six Pythagorean directions are in
-- Arithmetic.EuclideanDirectionsInstances.
module Arithmetic.EuclideanDirections where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidth using (Weights; wDir)
open import Arithmetic.ProjectionChain using (Polygon; edges; vertices; dot)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Arithmetic.ZonogonWidth using (cab; sumL; wDir-vertices)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

record Calibrated (D : Weights) (κ : ℚ) (T : List Point) : Set where
  constructor calibrated
  field proof : All (λ t → cab D t ≡ κ) T

-- λ·t
scaleV : ℚ → Point → Point
scaleV l (t₁ , t₂) = l * t₁ , l * t₂

-- A decomposition of edges into rational multiples of directions.
Edge : Set
Edge = Point × ℚ

edgeOf : Edge → Point
edgeOf (t , l) = scaleV l t

halfPer : List Edge → ℚ
halfPer Es = ½ * sumL (map (λ x → ∣ proj₂ x ∣) Es)

private
  dot-scale : ∀ u l t → dot u (scaleV l t) ≡ l * dot u t
  dot-scale (u₁ , u₂) l (t₁ , t₂) = go u₁ u₂ l t₁ t₂
    where
    go : ∀ a b l c d → a * (l * c) + b * (l * d) ≡ l * (a * c + b * d)
    go = solve-∀

  swap : ∀ c l a r → c * (l * a) + r ≡ l * (c * a) + r
  swap = solve-∀

cab-scale : ∀ D l t → cab D (scaleV l t) ≡ ∣ l ∣ * cab D t
cab-scale [] l t = sym (Q.*-zeroʳ ∣ l ∣)
cab-scale ((u , c) ∷ D) l t =
  trans (cong₂ _+_ (cong (c *_) (trans (cong ∣_∣ (dot-scale u l t)) (Q.∣p*q∣≡∣p∣*∣q∣ l (dot u t)))) (cab-scale D l t))
  (sym (go c ∣ l ∣ ∣ dot u t ∣ (cab D t)))
  where
  go : ∀ c a b r → a * (c * b + r) ≡ c * (a * b) + a * r
  go = solve-∀

-- Σ cab D (λᵢ tᵢ) = κ Σ |λᵢ| when every tᵢ is calibrated.
sum-cab-Es : ∀ {D κ} (Es : List Edge) → All (λ x → cab D (proj₁ x) ≡ κ) Es →
  sumL (map (cab D) (map edgeOf Es)) ≡ κ * sumL (map (λ x → ∣ proj₂ x ∣) Es)
sum-cab-Es {κ = κ} [] All.[] = sym (Q.*-zeroʳ κ)
sum-cab-Es {D} {κ} ((t , l) ∷ Es) (ct All.∷ cs) =
  trans (cong₂ _+_ (trans (cab-scale D l t) (cong (∣ l ∣ *_) ct)) (sum-cab-Es {D} {κ} Es cs))
        (trans (cong (_+ κ * sumL (map (λ x → ∣ proj₂ x ∣) Es)) (Q.*-comm ∣ l ∣ κ)) (sym (Q.*-distribˡ-+ κ ∣ l ∣ (sumL (map (λ x → ∣ proj₂ x ∣) Es)))))

-- Every direction of Es lies in the calibrated list T.
in-T : ∀ {D κ T} → Calibrated D κ T → (Es : List Edge) → All (λ x → proj₁ x ∈ T) Es →
  All (λ x → cab D (proj₁ x) ≡ κ) Es
in-T cal Es mem = All.map (λ {x} m → All.lookup (Calibrated.proof cal) m) mem

-- Theorem.  wDir D V = ½ · κ · Σ|λᵢ|.
wDir-euclid : ∀ {D κ T} → Calibrated D κ T → ∀ P p (Es : List Edge) → edges P ≡ map edgeOf Es →
  All (λ x → proj₁ x ∈ T) Es → wDir D (vertices p (edges P)) ≡ ½ * (κ * sumL (map (λ x → ∣ proj₂ x ∣) Es))
wDir-euclid {D} {κ} cal P p Es eq mem =
  trans (wDir-vertices D P p) (cong (½ *_) (trans (cong (sumL ∘ map (cab D)) eq) (sum-cab-Es {D} {κ} Es (in-T cal Es mem))))
  where open import Function.Base using (_∘_)

-- Calibration with κ = 1 gives half the Euclidean perimeter of ∑|λᵢ| unit-direction edges.
wDir-halfPer : ∀ {D T} → Calibrated D 1ℚ T → ∀ P p (Es : List Edge) → edges P ≡ map edgeOf Es →
  All (λ x → proj₁ x ∈ T) Es → wDir D (vertices p (edges P)) ≡ halfPer Es
wDir-halfPer cal P p Es eq mem = trans (wDir-euclid cal P p Es eq mem) (cong (½ *_) (Q.*-identityˡ (sumL (map (λ x → ∣ proj₂ x ∣) Es))))
