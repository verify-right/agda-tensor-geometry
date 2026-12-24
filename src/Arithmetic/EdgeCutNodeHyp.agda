{-# OPTIONS --safe --without-K #-}
-- NodeGeomHyp (Arithmetic.NodeGeomWidth) of the edge cut of Z ++ E, from the price laws and the
-- converse of `between-geom`.
--
-- Setting: Arithmetic.EdgeCutLists.Over.At W with W = Z ++ E, E = [x₁, x₂] the ordered crossings
-- (Arithmetic.EdgeCutCrossingsOrdered), and the point cut mk-cut of W.
--
-- Proved from geometry (this module and Arithmetic.EdgeCutCutField):
--   cut          Arithmetic.EdgeCutCutField.cut-field
--   pk, qk       the sites of x₁, x₂ lie in C ⊆ meet
--   line         a site of the seam K = meet has orient = 0 or is a crossing, so lies on conv Z ∩ line
--                ⊆ [x₁, x₂] (Arithmetic.EdgeCutCrossingsOrdered.ordered-LH)
-- Needed from the price (record `PriceConverseLaws`, not implied by the other laws):
--   between-conv   Conv (∈L [P p, P q]) (P z) → Between p z q    (converse of between-geom)
-- Needed from the polygon (`CrossingEdge`): each crossing lies on a segment between two points of Z.
-- With them: hull⁺, hull⁻ (sites on the line lie between the crossings) and cert.
-- The global law Conv (sites Z) (P z) → Hull Z z is not assumed.
module Arithmetic.EdgeCutNodeHyp where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; ∃)

open Calc QPlane using (Conv)

-- Each crossing of the line with conv Z lies on a segment between two points of Z.
-- (True for the crossings of a convex polygon: they lie on an edge. Not proved here.)
CrossingEdge : List Point → List Point → Set
CrossingEdge Z E = ∀ {x} → x ∈ E → ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) x

open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖; side⁺; side⁻; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutTreeMeasure using () renaming (Y⁺ to Y⁺ᵐ; Y⁻ to Y⁻ᵐ)
open import Arithmetic.EdgeCutCrossingsOrdered using (crossings-ordered; ordered-x₁; ordered-x₂; ordered-LH)
open import Arithmetic.EdgeCutCutField using (cut-field)
open import Arithmetic.EdgeCutGeometry using (Crossings; mk-cut; edgeSign; sign-of; sign-0; sign-⊕; sign-⊖)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.EdgeCutSign using ()
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PlanarSeparationInstance using (hull→conv)
open import Arithmetic.PointCutTree using (PCut; Y⁺; Y⁻; ∈-part; open⁺; open⁻)
open import Arithmetic.PointUniverse using (maskOf; located⇒∈; ∈⇒located)
import Arithmetic.EuclideanPriceLaws as EPL
import Arithmetic.ListPrice
import Arithmetic.ListUniverse as LU
import Arithmetic.MaskSites as MS
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (_∪_; _∩_; inside) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∩q⁺; x∈p∩q⁻)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (0ℚ; _<_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Fin.Base using (Fin)
open import Arithmetic.EdgeCutGeometry using (Crossings)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
open import Arithmetic.PointCutFlatten using (Y⁺-mask; Y⁻-mask)
import Arithmetic.HullCutPrice as HC
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Subset using (Subset)
open import Data.Fin.Subset.Properties using (x∈p∪q⁻)
open import Arithmetic.PlanarHull using (hull-point)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)


-- Membership of a site in a mask of a list is membership of its point in the list.
module Idx {N : ℕ} (pts : Vec Point N) (s : Point → Sign) where
  private Pp = lookup pts

  in⁻ : ∀ {A i} → i ∈ˢ maskOf pts A → Pp i ∈ A
  in⁻ {A} {i} m = located⇒∈ pts (i , VP.[]=⇒lookup m , refl)

  in⁺ : ∀ {A i} → Pp i ∈ A → i ∈ˢ maskOf pts A
  in⁺ {A} {i} m = VP.lookup⇒[]= i (maskOf pts A) (proj₁ (proj₂ (∈⇒located pts m i refl)))

  -- The points of a closed side (Arithmetic.MaskSites.Closed).
  closed : ∀ f {A E i} → i ∈ˢ ((maskOf pts A ∩ V.map f (V.map s pts)) ∪ maskOf pts E) →
    (Pp i ∈ A × f (s (Pp i)) ≡ inside) ⊎ Pp i ∈ E
  closed f {A} {E} {i} m with MS.Closed.sites-closed⁻ pts s f {maskOf pts A} {maskOf pts E} (i , m , refl)
  ... | inj₁ ((j , mj , e) , h) = inj₁ (located⇒∈ pts (j , VP.[]=⇒lookup mj , e) , h)
  ... | inj₂ (j , mj , e) = inj₂ (located⇒∈ pts (j , VP.[]=⇒lookup mj , e))

zero-sign : ∀ σ → side⁺ σ ≡ inside → side⁻ σ ≡ inside → σ ≡ 0s
zero-sign ⊕ _ ()
zero-sign 0s _ _ = refl
zero-sign ⊖ () _

module Node (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Over G L S D H ℓ isℓ total δL P using (module At)

  -- The converse of `between-geom` on the universe of W.
  record PriceConverseLaws (W : List Point) : Set where
    open At W
    field
      between-conv : ∀ {i z j} → Conv (∈L (lookup pts i ∷ lookup pts j ∷ [])) (lookup pts z) →
        Gm.T.O.St.Between i z j


  -- The Euclidean price laws (Arithmetic.EuclideanPriceLaws) on the universe of W.
  module PL (W : List Point) where
    private module A = At W
    open EPL.Over {A.N} G L S D H ℓ isℓ total A.R.δ A.R.sub-δ A.R.point-δ A.R.grows-δ A.R.cancel-δ A.pts public
      using (EuclideanPriceLaws)

  module Build (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
    (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
    (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

    private
      cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
      x₁ = Crossings.x₁ cr
      x₂ = Crossings.x₂ cr
      E′ = Crossings.E cr
      W = Z ++ E′
      c = mk-cut cr a∈ a⁺ b∈ b⁻
      module A = At W
      module I = Idx A.pts (edgeSign p q)
      Pp = lookup A.pts
      x₁∈W : x₁ ∈ W
      x₁∈W = ∈-++⁺ʳ Z (here refl)
      x₂∈W : x₂ ∈ W
      x₂∈W = ∈-++⁺ʳ Z (there (here refl))
      i₁ i₂ : Fin A.N
      i₁ = A.site x₁∈W
      i₂ = A.site x₂∈W
      e₁ : Pp i₁ ≡ x₁
      e₁ = proj₂ (LU.covers W x₁∈W)
      e₂ : Pp i₂ ≡ x₂
      e₂ = proj₂ (LU.covers W x₂∈W)

      conv-E : ∀ {x} → x ∈ E′ → Conv (∈L (x₁ ∷ x₂ ∷ [])) x
      conv-E (here refl) = Calc.gen QPlane (here refl)
      conv-E (there (here refl)) = Calc.gen QPlane (there (here refl))

      on-line : ∀ {x} → x ∈ W → orient p q x ≡ 0ℚ → Conv (∈L (x₁ ∷ x₂ ∷ [])) x
      on-line {x} m o with ∈-++⁻ Z m
      ... | inj₁ z = hull→conv (ordered-LH p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q (hull-point z) o)
      ... | inj₂ e = conv-E e

      sg0 : ∀ {x} → edgeSign p q x ≡ 0s → orient p q x ≡ 0ℚ
      sg0 {x} h = sym (sign-0 (orient p q x) h)

    module Fields (pcl : PriceConverseLaws W) (ce : CrossingEdge Z E′)
      (laws : PL.EuclideanPriceLaws W) where
      open PriceConverseLaws pcl

      betw : ∀ {z} → Conv (∈L (x₁ ∷ x₂ ∷ [])) (Pp z) → A.Gm.T.O.St.Between i₁ z i₂
      betw {z} cv = between-conv (subst₂ (λ u v → Conv (∈L (u ∷ v ∷ [])) (Pp z)) (sym e₁) (sym e₂) cv)

      online-betw : ∀ {z} → Pp z ∈ W → orient p q (Pp z) ≡ 0ℚ → A.Gm.T.O.St.Between i₁ z i₂
      online-betw m o = betw (on-line m o)

      seam-betw : ∀ {z} → Pp z ∈ E′ → A.Gm.T.O.St.Between i₁ z i₂
      seam-betw m = betw (conv-E m)

      inE₁ : Pp i₁ ∈ E′
      inE₁ = subst (_∈ E′) (sym e₁) (here refl)
      inE₂ : Pp i₂ ∈ E′
      inE₂ = subst (_∈ E′) (sym e₂) (there (here refl))

      pk : i₁ ∈ˢ meet (V.map (edgeSign p q) A.pts) (maskOf A.pts W) (maskOf A.pts E′)
      pk = x∈p∩q⁺ (x∈p∪q⁺ (inj₂ (I.in⁺ {E′} inE₁)) , x∈p∪q⁺ (inj₂ (I.in⁺ {E′} inE₁)))
      qk : i₂ ∈ˢ meet (V.map (edgeSign p q) A.pts) (maskOf A.pts W) (maskOf A.pts E′)
      qk = x∈p∩q⁺ (x∈p∪q⁺ (inj₂ (I.in⁺ {E′} inE₂)) , x∈p∪q⁺ (inj₂ (I.in⁺ {E′} inE₂)))

      private
        module PH = HC.Price {A.N} commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤
          A.R.δ A.R.sub-δ A.R.point-δ A.R.grows-δ A.R.cancel-δ ≤-antisym
        ss = V.map (edgeSign p q) A.pts
        Zm = maskOf A.pts W
        C = maskOf A.pts E′

        Y⁺∈ : ∀ {z} → Pp z ∈ Y⁺ c → z ∈ˢ Y⁺ᵐ ss Zm C
        Y⁺∈ m = subst (_ ∈ˢ_) (sym (Y⁺-mask A.pts A.inj c (LU.covers W))) (I.in⁺ {Y⁺ c} m)

        Y⁻∈ : ∀ {z} → Pp z ∈ Y⁻ c → z ∈ˢ Y⁻ᵐ ss Zm C
        Y⁻∈ m = subst (_ ∈ˢ_) (sym (Y⁻-mask A.pts A.inj c (LU.covers W))) (I.in⁺ {Y⁻ c} m)

        hull⁺-at : ∀ {z} σ → edgeSign p q (Pp z) ≡ σ → Pp z ∈ W → side⁺ σ ≡ inside →
          A.Gm.T.O.St.Hull (Y⁺ᵐ ss Zm C) z
        hull⁺-at {z} ⊕ eq mz _ = PH.given (Y⁺∈ (∈-++⁺ˡ (∈-part mz eq)))
        hull⁺-at {z} 0s eq mz _ = PH.segment (PH.given (Y⁺∈ (∈-++⁺ʳ (open⁺ (PCut.sg c) W) inE₁))) (PH.given (Y⁺∈ (∈-++⁺ʳ (open⁺ (PCut.sg c) W) inE₂)))
          (online-betw mz (sg0 {Pp z} eq))
        hull⁺-at {z} ⊖ eq mz ()

        hull⁻-at : ∀ {z} σ → edgeSign p q (Pp z) ≡ σ → Pp z ∈ W → side⁻ σ ≡ inside →
          A.Gm.T.O.St.Hull (Y⁻ᵐ ss Zm C) z
        hull⁻-at {z} ⊖ eq mz _ = PH.given (Y⁻∈ (∈-++⁺ˡ (∈-part mz eq)))
        hull⁻-at {z} 0s eq mz _ = PH.segment (PH.given (Y⁻∈ (∈-++⁺ʳ (open⁻ (PCut.sg c) W) inE₁))) (PH.given (Y⁻∈ (∈-++⁺ʳ (open⁻ (PCut.sg c) W) inE₂)))
          (online-betw mz (sg0 {Pp z} eq))
        hull⁻-at {z} ⊕ eq mz ()

      hull⁺ : ∀ {z} → z ∈ˢ closedSide⁺ ss Zm C → A.Gm.T.O.St.Hull (Y⁺ᵐ ss Zm C) z
      hull⁺ {z} m = go (I.closed side⁺ {W} {E′} m)
        where
        go : (Pp z ∈ W × side⁺ (edgeSign p q (Pp z)) ≡ inside) ⊎ Pp z ∈ E′ → A.Gm.T.O.St.Hull (Y⁺ᵐ ss Zm C) z
        go (inj₂ e) = PH.given (Y⁺∈ (∈-++⁺ʳ (open⁺ (PCut.sg c) W) e))
        go (inj₁ (mz , h)) = hull⁺-at (edgeSign p q (Pp z)) refl mz h

      hull⁻ : ∀ {z} → z ∈ˢ closedSide⁻ ss Zm C → A.Gm.T.O.St.Hull (Y⁻ᵐ ss Zm C) z
      hull⁻ {z} m = go (I.closed side⁻ {W} {E′} m)
        where
        go : (Pp z ∈ W × side⁻ (edgeSign p q (Pp z)) ≡ inside) ⊎ Pp z ∈ E′ → A.Gm.T.O.St.Hull (Y⁻ᵐ ss Zm C) z
        go (inj₂ e) = PH.given (Y⁻∈ (∈-++⁺ʳ (open⁻ (PCut.sg c) W) e))
        go (inj₁ (mz , h)) = hull⁻-at (edgeSign p q (Pp z)) refl mz h

      line : ∀ {z} → z ∈ˢ meet ss Zm C → A.Gm.T.O.St.Between i₁ z i₂
      line {z} m = go (I.closed side⁺ {W} {E′} (proj₁ sides)) (I.closed side⁻ {W} {E′} (proj₂ sides))
        where
        sides : z ∈ˢ closedSide⁺ ss Zm C × z ∈ˢ closedSide⁻ ss Zm C
        sides = x∈p∩q⁻ (closedSide⁺ ss Zm C) (closedSide⁻ ss Zm C) m
        go : (Pp z ∈ W × side⁺ (edgeSign p q (Pp z)) ≡ inside) ⊎ Pp z ∈ E′ →
          (Pp z ∈ W × side⁻ (edgeSign p q (Pp z)) ≡ inside) ⊎ Pp z ∈ E′ → A.Gm.T.O.St.Between i₁ z i₂
        go (inj₂ e) _ = seam-betw e
        go (inj₁ _) (inj₂ e) = seam-betw e
        go (inj₁ (mz , h⁺)) (inj₁ (_ , h⁻)) =
          online-betw mz (sg0 {Pp z} (zero-sign (edgeSign p q (Pp z)) h⁺ h⁻))

      cert : ∀ {z} → z ∈ˢ C → A.Gm.T.O.St.Hull Zm z
      cert {z} m = go (ce (I.in⁻ {E′} m))
        where
        go : (∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) (Pp z)) → A.Gm.T.O.St.Hull Zm z
        go (u , v , u∈ , v∈ , cv) = seg (LU.covers W (∈-++⁺ˡ u∈)) (LU.covers W (∈-++⁺ˡ v∈))
          where
          seg : (∃ λ iu → lookup A.pts iu ≡ u) → (∃ λ iv → lookup A.pts iv ≡ v) → A.Gm.T.O.St.Hull Zm z
          seg (iu , eu) (iv , ev) = PH.segment
            (PH.given (I.in⁺ {W} (subst (_∈ W) (sym eu) (∈-++⁺ˡ u∈))))
            (PH.given (I.in⁺ {W} (subst (_∈ W) (sym ev) (∈-++⁺ˡ v∈))))
            (between-conv (subst₂ (λ a b → Conv (∈L (a ∷ b ∷ [])) (Pp z)) (sym eu) (sym ev) cv))

      -- NodeGeomHyp of the edge cut.
      nodeGeomHyp : A.GeomHyp c x₁ x₂ refl (λ {x} m → ∈-++⁺ʳ Z m)
      nodeGeomHyp = record
        { hull-geom = laws.hull-geom
        ; between-geom = laws.between-geom
        ; price = laws.price
        ; pk = pk
        ; qk = qk
        ; cert = cert
        ; line = line
        ; hull⁺ = hull⁺
        ; hull⁻ = hull⁻
        ; cut = cut-field p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q e₂ e₁
        }
        where module laws = PL.EuclideanPriceLaws W laws
