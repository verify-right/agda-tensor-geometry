{-# OPTIONS --safe --without-K #-}
-- Support functions of K − K and of the zonogon Σ[0, eᵢ] agree.
--
-- Let K be an angle-sorted rational polygon with edges e₁, …, e_m
-- (Arithmetic.ProjectionChain.Polygon). For a direction u put gᵢ = ⟨u,eᵢ⟩ and
--
--   z(u) = Σ max(0, gᵢ).
--
-- Theorem `difference-support`. Over the vertices q, q′ of K,
-- ⟨u,q⟩ − ⟨u,q′⟩ ≤ z(u), with equality for some pair.
-- Theorem `zonogon-support`. Over the subset sums s of e₁, …, e_m,
-- ⟨u,s⟩ ≤ z(u), with equality for some subset.
--
-- So the point sets {q − q′} and {Σ_{i∈S} eᵢ}, whose convex hulls are
-- K + (−K) and Σ[0,eᵢ], have the same support function on ℚ². The proof
-- is Arithmetic.ProjectionChain.projection-width-twice together with
-- Σ gᵢ = 0, which turns ½ Σ|gᵢ| into Σ max(0, gᵢ).
--
-- Scope. This is equality of support functions on finite point sets,
-- which is weaker than equality of the convex hulls (Eto, or Schneider,
-- Convex Bodies: The Brunn–Minkowski Theory, Thm 1.7.1 and Section 3.5,
-- for the zonotope identity). Passing from equal support functions to
-- equal hulls needs a separation lemma that this module does not supply.
module Arithmetic.PolygonSupport where

open import Arithmetic.ChainSpread
open import Arithmetic.ProjectionChain
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺; map⁻; map⁺)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; _⊔_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Positive parts

posSum : List ℚ → ℚ
posSum []       = 0ℚ
posSum (a ∷ as) = (a ⊔ 0ℚ) + posSum as

private
  abs-pos : ∀ a → ∣ a ∣ + a ≡ (a ⊔ 0ℚ) + (a ⊔ 0ℚ)
  abs-pos a with Q.≤-total 0ℚ a
  ... | inj₁ 0≤a = trans (cong (_+ a) (Q.0≤p⇒∣p∣≡p 0≤a))
                     (cong₂ _+_ (sym (Q.p≥q⇒p⊔q≡p 0≤a)) (sym (Q.p≥q⇒p⊔q≡p 0≤a)))
  ... | inj₂ a≤0 = trans (cong (_+ a) (trans (sym (Q.∣-p∣≡∣p∣ a)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ a≤0))))
                     (trans (lem a) (cong₂ _+_ (sym (Q.p≤q⇒p⊔q≡q a≤0)) (sym (Q.p≤q⇒p⊔q≡q a≤0))))
    where
    lem : ∀ a → - a + a ≡ 0ℚ + 0ℚ
    lem = solve-∀

-- Σ|aᵢ| + Σaᵢ = 2 Σ max(0, aᵢ).
absSum+sum : ∀ as → absSum as + sumℚ as ≡ posSum as + posSum as
absSum+sum []       = refl
absSum+sum (a ∷ as) =
  trans (lem ∣ a ∣ (absSum as) a (sumℚ as))
    (trans (cong₂ _+_ (abs-pos a) (absSum+sum as)) (lem2 (a ⊔ 0ℚ) (posSum as)))
  where
  lem : ∀ x y a s → (x + y) + (a + s) ≡ (x + a) + (y + s)
  lem = solve-∀
  lem2 : ∀ x p → (x + x) + (p + p) ≡ (x + p) + (x + p)
  lem2 = solve-∀

-- The projected width is Σ max(0, gᵢ).
width-posSum : ∀ P u p → maxProj P u p - minProj P u p ≡ posSum (map (dot u) (edges P))
width-posSum P u p = double-inj
  (trans (projection-width-twice P u p)
    (trans (sym (Q.+-identityʳ (absSum a)))
      (trans (cong (λ w → absSum a + w) (sym (edge-sum-zero P u)))
             (absSum+sum a))))
  where a = map (dot u) (edges P)

------------------------------------------------------------------------
-- Vertex differences

-- Theorem. Differences of vertex projections are bounded by z(u) and the
-- bound is attained.
difference-support : ∀ P u p →
  let z = posSum (map (dot u) (edges P))
      V = vertices p (edges P)
  in All (λ q → All (λ q′ → dot u q - dot u q′ ≤ z) V) V
     × ∃ λ q → ∃ λ q′ → q ∈ V × q′ ∈ V × dot u q - dot u q′ ≡ z
difference-support P u p =
  All.map (λ {q} hq → All.map (λ {q′} hq′ → bound hq hq′) (minProj-bound P u p)) (maxProj-bound P u p)
  , q , q′ , q∈ , q′∈ , trans (cong₂ _-_ qeq q′eq) (width-posSum P u p)
  where
  bound : ∀ {q q′} → dot u q ≤ maxProj P u p → minProj P u p ≤ dot u q′ →
          dot u q - dot u q′ ≤ posSum (map (dot u) (edges P))
  bound {q} {q′} hq hq′ =
    Q.≤-trans (Q.+-mono-≤ hq (Q.neg-antimono-≤ hq′))
              (Q.≤-reflexive (width-posSum P u p))
  q  = proj₁ (maxProj-attained P u p)
  q′ = proj₁ (minProj-attained P u p)
  q∈ = proj₁ (proj₂ (maxProj-attained P u p))
  q′∈ = proj₁ (proj₂ (minProj-attained P u p))
  qeq = proj₂ (proj₂ (maxProj-attained P u p))
  q′eq = proj₂ (proj₂ (minProj-attained P u p))

------------------------------------------------------------------------
-- Subset sums

-- All sums of sub-multisets of the edges: the vertices of Σ[0, eᵢ] lie
-- among them.
add : Vec → Vec → Vec
add (e₁ , e₂) (s₁ , s₂) = e₁ + s₁ , e₂ + s₂

subsetSums : List Vec → List Vec
subsetSums []       = (0ℚ , 0ℚ) ∷ []
subsetSums (e ∷ es) = subsetSums es ++ map (add e) (subsetSums es)

private
  dot-add′ : ∀ u e s → dot u (add e s) ≡ dot u e + dot u s
  dot-add′ (u₁ , u₂) (e₁ , e₂) (s₁ , s₂) = lem u₁ u₂ e₁ e₂ s₁ s₂
    where
    lem : ∀ u₁ u₂ e₁ e₂ s₁ s₂ →
      u₁ * (e₁ + s₁) + u₂ * (e₂ + s₂) ≡ (u₁ * e₁ + u₂ * e₂) + (u₁ * s₁ + u₂ * s₂)
    lem = solve-∀

  dot-zero : ∀ u → dot u (0ℚ , 0ℚ) ≡ 0ℚ
  dot-zero (u₁ , u₂) = lem u₁ u₂
    where
    lem : ∀ u₁ u₂ → u₁ * 0ℚ + u₂ * 0ℚ ≡ 0ℚ
    lem = solve-∀

  0≤pos : ∀ g → 0ℚ ≤ g ⊔ 0ℚ
  0≤pos g = Q.p≤q⊔p g 0ℚ

  z≤pos : ∀ g z → z ≤ (g ⊔ 0ℚ) + z
  z≤pos g z = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ z))) (Q.+-monoˡ-≤ z (0≤pos g))

-- Theorem. Every subset sum has projection at most z(u).
zonogon-bound : ∀ u es → All (λ s → dot u s ≤ posSum (map (dot u) es)) (subsetSums es)
zonogon-bound u []       = Q.≤-reflexive (dot-zero u) ∷ []
zonogon-bound u (e ∷ es) =
  ++⁺ (All.map (λ {s} h → Q.≤-trans h (z≤pos (dot u e) _)) ih)
      (map⁺
        (All.map (λ {s} h → Q.≤-trans (Q.≤-reflexive (dot-add′ u e s))
                                       (Q.+-mono-≤ (Q.p≤p⊔q (dot u e) 0ℚ) h)) ih))
  where
  ih = zonogon-bound u es

-- Theorem. The bound is attained by the subset of edges with ⟨u,e⟩ > 0.
zonogon-attained : ∀ u es →
  ∃ λ s → s ∈ subsetSums es × dot u s ≡ posSum (map (dot u) es)
zonogon-attained u []       = (0ℚ , 0ℚ) , here′ , dot-zero u
  where here′ = here refl
zonogon-attained u (e ∷ es) with zonogon-attained u es | Q.≤-total (dot u e) 0ℚ
... | s , s∈ , eq | inj₁ g≤0 =
  s , ∈-++⁺ˡ s∈ ,
  trans eq (trans (sym (Q.+-identityˡ _)) (cong (_+ _) (sym (Q.p≤q⇒p⊔q≡q g≤0))))
... | s , s∈ , eq | inj₂ 0≤g =
  add e s , ∈-++⁺ʳ _ (∈-map⁺ (add e) s∈) ,
  trans (dot-add′ u e s) (cong₂ _+_ (sym (Q.p≥q⇒p⊔q≡p 0≤g)) eq)
