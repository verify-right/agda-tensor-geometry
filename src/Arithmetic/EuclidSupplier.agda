{-# OPTIONS --safe --without-K #-}
-- Calibration supplier for the Euclidean length (explicit, constructive).
--
-- Over an ordered domain K with an embedding ι : ℚ → K and a Euclidean length ℓ in K
-- (ℓ e ≥ 0, ℓ e² = ι ‖e‖²; e.g. Rad with Arithmetic.RadicalUnionRoots.rad-total-length),
--
--   euclid-supplier : ∀ C x y → ∃ D, EuclidCalibrationD C x y D
--
-- where D = Arithmetic.EuclidChords.chordsD of the angle-sorted unit vectors of all edge
-- directions of the four hull polygons. Hence `euclid-pairD` holds without a certificate.
--
-- Construction. Each upper edge e has a unit vector b = ι(1/‖e‖²)·ℓe·ι e in K² with
-- ℓe·b = ι e (Arithmetic.EuclidUnit). Sort the b by angle (Arithmetic.UnitSort). The weights
-- ½(b_{j+1} − b_j) with b_{m+1} = −b₁ give Σⱼ |⟨½ dⱼ, e⟩| = ℓ e by the telescoping identity
-- Arithmetic.UnitChain.chain-variation. The explicit supplier is the midpoint rule for
-- Crofton's formula (Schneider, Convex Bodies, §5.3).
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedOperations using (standard; Operations; module Laws)
module Arithmetic.EuclidSupplier (K : OrderedDomain) (E : Embedding K) where

open OrderedDomain K
open Lemmas K hiding (_<_)
open Embedding E
open Lengths K E using (IsLenK; lengths)
open Operations (standard K) using (∣_∣)
private module L = Laws K (standard K)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidChords K E
open import Arithmetic.EuclidUnit K E
open import Arithmetic.UnitChain K using (Good; Before)
open import Arithmetic.UnitChord K using (V; Unit)
open import Arithmetic.UnitSort K using (isort; isort-sorted; isort-∈⁺; isort-∈⁻)
open import Arithmetic.ZonogonWidthDir K E
open import Arithmetic.DirectionalWidthDir K E using (dotP)
import Arithmetic.ProjectionChain as R
import Arithmetic.ProjectionChainEmbed K E as Em
import Arithmetic.ProjectionChainOver K (standard K) as P
open import Arithmetic.EuclidLength using (norm²)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; concat)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module _ (ℓ : Point → Carrier) (isℓ : ∀ e → IsLenK e (ℓ e)) where

  -- b ∈ bs is the unit vector of e: ℓ e · b = ι e.
  Unitized : Point → List V → Set
  Unitized e bs = ∃ λ b → b ∈ bs × ((ℓ e * proj₁ b ≡ ι (proj₁ e)) × (ℓ e * proj₂ b ≡ ι (proj₂ e)))

  unitize : ∀ Es → All R.Upper Es → ∃ λ bs → All Good bs × All (λ e → Unitized e bs) Es
  unitize [] [] = [] , [] , []
  unitize (e ∷ Es) (ue ∷ ues) with unitize Es ues | recip ue
  ... | bs , gbs , ws | q , hq =
    (b ∷ bs) , (unit-uvec q N e hq sq , uvec-upper q N ue 0≤N hq sq) ∷ gbs
    , (b , here refl , scale-uvec q N e hq sq) ∷ All.map (λ { (c , c∈ , s) → c , there c∈ , s }) ws
    where
    N = ℓ e
    sq : N * N ≡ ι (norm² e)
    sq = IsLenK.square (isℓ e)
    0≤N : 0# ≤ N
    0≤N = IsLenK.nonneg (isℓ e)
    b = uvec q N e

  -- A list of upper edges is calibrated by the chord weights of its sorted unit vectors.
  supplier-up : ∀ Es → All R.Upper Es → ∃ λ D → NonNegD D × All (λ e → cabD D e ≡ ℓ e) Es
  supplier-up Es ues with unitize Es ues
  ... | bs , gbs , ws = chordsD as , nonneg-chords as , All.map cal ws
    where
    as = isort bs
    gas : All Good as
    gas = All.tabulate (λ m → All.lookup gbs (isort-∈⁻ bs m))
    sorted = isort-sorted bs (All.map proj₂ gbs)
    cal : ∀ {e} → Unitized e bs → cabD (chordsD as) e ≡ ℓ e
    cal {e} (b , b∈ , s₁ , s₂) = chordsD-cal as gas sorted (isort-∈⁺ bs b∈) (IsLenK.nonneg (isℓ e)) s₁ s₂

  ------------------------------------------------------------------
  -- Polygons: edges of the lower half are negations of upper edges

  ℓ-neg : ∀ e → ℓ (R.neg e) ≡ ℓ e
  ℓ-neg e = sym (LengthLawsUnique (isℓ e) (isℓ (R.neg e)))
    where
    open import Arithmetic.LengthLaws using (LengthLaws)
    LengthLawsUnique : ∀ {a b} → IsLenK e a → IsLenK (R.neg e) b → a ≡ b
    LengthLawsUnique {a} {b} ia ib = LengthLaws.len-unique lengths (LengthLaws.len-neg lengths ia) ib

  private
    dot-neg₂ : ∀ u v → P.dot u (P.neg v) ≡ - P.dot u v
    dot-neg₂ (u₁ , u₂) (v₁ , v₂) = solve 4 (λ u₁ u₂ v₁ v₂ → (u₁ :* (:- v₁) :+ u₂ :* (:- v₂)) := (:- (u₁ :* v₁ :+ u₂ :* v₂))) refl u₁ u₂ v₁ v₂
      where open S using (solve; _:+_; _:*_; :-_; _:=_)

  cab-neg : ∀ D e → cabD D (R.neg e) ≡ cabD D e
  cab-neg [] e = refl
  cab-neg ((u , c) ∷ D) e = cong₂ _+_ (cong (c *_) (trans (cong ∣_∣ (trans (cong (P.dot u) (Em.embedVec-neg e)) (dot-neg₂ u (Em.embedVec e)))) (L.∣-p∣≡∣p∣ _))) (cab-neg D e)

  -- Upper directions of a polygon: its upper edges and the negated lower edges.
  Us : R.Polygon → List Point
  Us Pg = R.up Pg ++ map R.neg (R.lo Pg)

  Us-upper : ∀ Pg → All R.Upper (Us Pg)
  Us-upper Pg = AllP.++⁺ (R.up-upper Pg) (AllP.map⁺ (R.lo-upper Pg))

  cal-edges : ∀ D Pg → All (λ e → cabD D e ≡ ℓ e) (Us Pg) → All (λ e → cabD D e ≡ ℓ e) (R.edges Pg)
  cal-edges D Pg cal with AllP.++⁻ (R.up Pg) cal
  ... | cu , cl = AllP.++⁺ cu (All.map (λ {e} c → trans (sym (cab-neg D e)) (trans c (ℓ-neg e))) (AllP.map⁻ cl))

  conc-upper : ∀ Ps → All R.Upper (concat (map Us Ps))
  conc-upper [] = []
  conc-upper (Pg ∷ Ps) = AllP.++⁺ (Us-upper Pg) (conc-upper Ps)

  dist : ∀ {D} Ps → All (λ e → cabD D e ≡ ℓ e) (concat (map Us Ps)) → All (λ Pg → All (λ e → cabD D e ≡ ℓ e) (R.edges Pg)) Ps
  dist [] _ = []
  dist {D} (Pg ∷ Ps) c with AllP.++⁻ (Us Pg) c
  ... | c₁ , c₂ = cal-edges D Pg c₁ ∷ dist {D} Ps c₂

  supplier-polys : ∀ Ps → ∃ λ D → NonNegD D × All (λ Pg → All (λ e → cabD D e ≡ ℓ e) (R.edges Pg)) Ps
  supplier-polys Ps with supplier-up (concat (map Us Ps)) (conc-upper Ps)
  ... | D , nd , cal = D , nd , dist {D} Ps cal
