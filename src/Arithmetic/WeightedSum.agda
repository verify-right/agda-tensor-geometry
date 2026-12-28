{-# OPTIONS --safe --without-K #-}
-- Weighted sums over a finite list, with weights in an ordered domain K.
--
--   weighted D f = Σ_{(u,c)∈D} c · f u
--
-- For a fixed list D this is a linear map in f : Dir → K:
--   weighted-+      weighted D (f + g) = weighted D f + weighted D g
--   weighted-scale  weighted D (h · f) = h · weighted D f
--   weighted-sum    weighted D (Σᵢ fᵢ) = Σᵢ weighted D fᵢ
-- and it is monotone when all weights are nonnegative (weighted-mono). A directional width
-- Σ c · width u A and the cost of an edge Σ c · |⟨u,e⟩| are both weighted sums, so their laws
-- are these laws applied to the laws of a single direction.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
module Arithmetic.WeightedSum (K : OrderedDomain) {Dir : Set} where

open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)

open OrderedDomain K
open Lemmas K
open S using (solve; _:+_; _:*_; _:=_)

Weights : Set
Weights = List (Dir × Carrier)

NonNeg : Weights → Set
NonNeg = All (λ d → 0# ≤ proj₂ d)

weighted : Weights → (Dir → Carrier) → Carrier
weighted []            f = 0#
weighted ((u , c) ∷ D) f = c * f u + weighted D f

weighted-cong : ∀ D {f g} → (∀ u → f u ≡ g u) → weighted D f ≡ weighted D g
weighted-cong []            f≡g = refl
weighted-cong ((u , c) ∷ D) f≡g = cong₂ _+_ (cong (c *_) (f≡g u)) (weighted-cong D f≡g)

weighted-zero : ∀ D {f} → (∀ u → f u ≡ 0#) → weighted D f ≡ 0#
weighted-zero []            f≡0 = refl
weighted-zero ((u , c) ∷ D) f≡0 =
  trans (cong₂ _+_ (trans (cong (c *_) (f≡0 u)) (*-zeroʳ c)) (weighted-zero D f≡0)) (+-identityˡ 0#)

weighted-+ : ∀ D f g → weighted D (λ u → f u + g u) ≡ weighted D f + weighted D g
weighted-+ []            f g = sym (+-identityˡ 0#)
weighted-+ ((u , c) ∷ D) f g =
  trans (cong (c * (f u + g u) +_) (weighted-+ D f g))
        (solve 5 (λ c x y s t → ((c :* (x :+ y)) :+ (s :+ t)) := (((c :* x) :+ s) :+ ((c :* y) :+ t)))
          refl c (f u) (g u) (weighted D f) (weighted D g))

weighted-scale : ∀ D h f → weighted D (λ u → h * f u) ≡ h * weighted D f
weighted-scale []            h f = sym (*-zeroʳ h)
weighted-scale ((u , c) ∷ D) h f =
  trans (cong (c * (h * f u) +_) (weighted-scale D h f))
        (solve 4 (λ h c x s → ((c :* (h :* x)) :+ (h :* s)) := (h :* ((c :* x) :+ s)))
          refl h c (f u) (weighted D f))

weighted-sum : ∀ {E : Set} D (f : Dir → E → Carrier) es →
  weighted D (λ u → foldr _+_ 0# (map (f u) es)) ≡ foldr _+_ 0# (map (λ e → weighted D (λ u → f u e)) es)
weighted-sum D f []       = weighted-zero D (λ _ → refl)
weighted-sum D f (e ∷ es) =
  trans (weighted-+ D (λ u → f u e) (λ u → foldr _+_ 0# (map (f u) es)))
        (cong (weighted D (λ u → f u e) +_) (weighted-sum D f es))

-- If f u is h times a sum over es for each u, so is the weighted sum of f.
weighted-edges : ∀ {E : Set} D h {f} (g : Dir → E → Carrier) es → (∀ u → f u ≡ h * foldr _+_ 0# (map (g u) es)) →
  weighted D f ≡ h * foldr _+_ 0# (map (λ e → weighted D (λ u → g u e)) es)
weighted-edges D h g es f≡ =
  trans (weighted-cong D f≡) (trans (weighted-scale D h _) (cong (h *_) (weighted-sum D g es)))

weighted-mono : ∀ {D} → NonNeg D → ∀ {f g} → (∀ u → f u ≤ g u) → weighted D f ≤ weighted D g
weighted-mono []                      f≤g = ≤-refl
weighted-mono {(u , c) ∷ D} (0≤c ∷ nd) f≤g =
  +-mono-≤ (*-monoˡ-≤-nonneg c 0≤c (f≤g u)) (weighted-mono nd f≤g)

-- An inequality between sums of two values, such as submodularity, holds for weighted sums.
weighted-mono₂ : ∀ {D} → NonNeg D → ∀ {f g h k} → (∀ u → f u + g u ≤ h u + k u) →
  weighted D f + weighted D g ≤ weighted D h + weighted D k
weighted-mono₂ {D} nd {f} {g} {h} {k} le =
  subst₂ _≤_ (weighted-+ D f g) (weighted-+ D h k) (weighted-mono nd le)
