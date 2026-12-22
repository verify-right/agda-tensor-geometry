{-# OPTIONS --safe --without-K #-}
-- Geometric hulls of positioned sites as PathHull certificates.
--
-- Eto, The Integers We Thought We Knew, Corollary A.4(c) and Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Sites are Fin n with positions pts. The price geometry is that of
-- Arithmetic.HullCutPrice.Price over an ordered abelian group G (ℚ in `Sites`), with the pair price
-- the length of the positions:  δ {p,q} = ℓ (pts p) (pts q).
--
--   between-split   pts z = mix s (pts p) (pts q)  gives  Between p z q
--   segment-split   the same as one PathHull segment step
--   hull-sites      every site z whose position lies in the convex hull
--                   (Arithmetic.CutGeometry.Hull) of the positions of Z
--                   has a PathHull certificate, provided every
--                   intermediate point of the hull is the position of a
--                   site (`locate`). The finite universe must contain
--                   those auxiliary points.
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutSiteHullPrice {n : ℕ} where

open import Arithmetic.ConvexSplit using (Point; Split; module Blend)
open import Arithmetic.CutGeometry using (gen; mix) renaming (Hull to GHull)
open import Arithmetic.CutSiteHull using (module Over)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling; ℚ-group; ℚ-scaling)
open import Level using () renaming (zero to lzero)
open import Arithmetic.CutSeamSites using (Located)
open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.HullCutPrice {n} using (module Price)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; Nonempty; _⊆_)
open import Data.Product.Base using (_,_; _×_; ∃)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Vec.Properties using (lookup⇒[]=)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  Site = Fin n
  Mask = Subset n

module SitesOver (G : OrderedAbelianGroup lzero lzero) (S : Scaling G)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (pts : Vec Point n) (ℓ : Point → Point → V) (L : Over.LengthLawsG G S ℓ)
  (δ : Mask → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ) where

  open Price commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ sub
    point grows cancel ≤-antisym public
    using (d; Between; Hull; given; segment)

  -- The pair price is the length of the positions.
  module _ (pair-length : ∀ p q → d p q ≡ ℓ (lookup pts p) (lookup pts q)) where

    between-split : ∀ {a b} (s : Split a b) {p z q} →
      lookup pts z ≡ Blend.mix s (lookup pts p) (lookup pts q) → Between p z q
    between-split s {p} {z} {q} at =
      ≤-trans (≤-reflexive (trans (cong₂+ (pair-length p z) (pair-length z q))
        (trans (cong₂+ (cong (ℓ _) at) (cong (λ x → ℓ x _) at))
          (trans (Over.segment-sumG G S L s _ _) (sym (pair-length p q))))))
        ≤-refl
      where
      cong₂+ : ∀ {x x′ y y′ : V} → x ≡ x′ → y ≡ y′ → x + y ≡ x′ + y′
      cong₂+ refl refl = refl

    segment-split : ∀ {Z a b} (s : Split a b) {p z q} →
      Hull Z p → Hull Z q →
      lookup pts z ≡ Blend.mix s (lookup pts p) (lookup pts q) → Hull Z z
    segment-split s hp hq at = segment hp hq (between-split s at)

    -- Sites of the geometric hull of the positions of Z. `locate` says
    -- that every point of the hull is the position of a site.
    hull-sites : ∀ {Z : Mask} →
      (∀ {x} → GHull (Located pts Z) x → ∃ λ k → lookup pts k ≡ x) →
      ∀ {x} → GHull (Located pts Z) x → ∃ λ i → Hull Z i × (lookup pts i ≡ x)
    hull-sites locate (gen (i , in-Z , at)) = i , given (lookup⇒[]= i _ in-Z) , at
    hull-sites locate (mix s hp hq) with hull-sites locate hp | hull-sites locate hq
    ... | i , hi , ei | j , hj , ej with locate (mix s hp hq)
    ...   | k , ek = k , segment-split s hi hj (trans ek (cong₂mix s ei ej)) , ek
      where
      cong₂mix : ∀ {a b} (s′ : Split a b) {p p′ q q′} → p′ ≡ p → q′ ≡ q →
        Blend.mix s′ p q ≡ Blend.mix s′ p′ q′
      cong₂mix _ refl refl = refl

-- Rational lengths.
module Sites = SitesOver ℚ-group ℚ-scaling
