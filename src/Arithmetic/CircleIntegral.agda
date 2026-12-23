{-# OPTIONS --safe --without-K #-}
-- CONDITIONAL. A four-law interface for the mean-width integral, and the
-- bridge  ½ ⊙ ∮ h_K = ½ ⊙ perimeter(K)  derived from it.
--
-- Nothing here constructs an integral. `CircleIntegral` is a record of laws
-- that an integral over the circle of directions ∮ f = ∫₀^{2π} f(cos θ, sin θ) dθ
-- would satisfy. Every theorem below is conditional on an inhabitant of the
-- record; the only inhabitant supplied (Arithmetic.CircleIntegralExample) is
-- degenerate (ℓ = 0). Discharging the record for a real integral needs
-- sin, cos, π and ∫₀^{2π}|cos θ| dθ = 4, which this library does not have.
--
-- Interface (integrands are named syntax with an evaluation map `ev`):
--   I1  integrands are closed under 𝟎, ⊕, rational multiples, the flip
--       f ↦ f∘(−), and contain |⟨e,·⟩|, ⟨c,·⟩ and the support functions h_P;
--   I2  ∮ is additive and ℚ-homogeneous, and depends only on `ev`;
--   I3  ∮ (flip f) = ∮ f  (rotation by π);
--   I4  ∮ |⟨e,·⟩| = 4 ⊙ ℓ(e), where ℓ(e) is the length of e.
-- The values live in an ordered abelian group G with a rational scaling ⊙
-- (Arithmetic.OrderedGroup), so lengths need not be rational. The scaling is
-- assumed to distribute over the sum (Arithmetic.Halving.DistribOverSum) and
-- to be multiplicative, a ⊙ (b ⊙ x) = (a·b) ⊙ x (`ScaleMul`).
--
-- Derived (Arithmetic.PolygonWidthIdentity supplies the finite identity):
--   translation-invariance   ∮ ⟨c,·⟩ = 0
--   mean-width-integral      ∮ h_P = Σ ℓ(eᵢ)   (the perimeter)
--   bridge                   ½ ⊙ ∮ h_P = ½ ⊙ perimeter
-- Source of the strategy: Eto, via the half-perimeter formula for the mean
-- width; for ∫₀^{2π}|cos| = 4 and the Cauchy surface-area formula see
-- Schneider, Convex Bodies: The Brunn–Minkowski Theory, Section 5.3.
module Arithmetic.CircleIntegral where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonWidthIdentity using (h; ½; width-identity)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; dot; neg)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Rational.Base as R using (ℚ; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Integer.Base using (+_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

four : ℚ
four = R._/_ (+ 4) 1

module _ (G : OrderedAbelianGroup lzero lzero) (S : Scaling G) where
  open OrderedAbelianGroup G renaming (_+_ to _⊹_)
  open Scaling S

  -- Multiplicativity of the scaling.
  ScaleMul : Set
  ScaleMul = ∀ a b x → a ⊙ (b ⊙ x) ≡ (a R.* b) ⊙ x

module Interface (G : OrderedAbelianGroup lzero lzero) (S : Scaling G)
                 (ℓ : Vec → OrderedAbelianGroup.Carrier G) where
  open OrderedAbelianGroup G renaming (_+_ to _⊹_)
  open Scaling S

  record CircleIntegral : Set₁ where
    field
      Integrand : Set
      ev        : Integrand → Vec → ℚ
      𝟎         : Integrand
      _⊕_       : Integrand → Integrand → Integrand
      _•_       : ℚ → Integrand → Integrand
      flip      : Integrand → Integrand
      absd lin  : Vec → Integrand
      supp      : Polygon → Vec → Integrand
      ev-𝟎      : ∀ u → ev 𝟎 u ≡ R.0ℚ
      ev-⊕      : ∀ f g u → ev (f ⊕ g) u ≡ ev f u R.+ ev g u
      ev-•      : ∀ a f u → ev (a • f) u ≡ a R.* ev f u
      ev-flip   : ∀ f u → ev (flip f) u ≡ ev f (neg u)
      ev-absd   : ∀ e u → ev (absd e) u ≡ ∣ dot u e ∣
      ev-lin    : ∀ c u → ev (lin c) u ≡ dot u c
      ev-supp   : ∀ P p u → ev (supp P p) u ≡ h P p u
      ∮         : Integrand → Carrier
      ∮-ext     : ∀ {f g} → (∀ u → ev f u ≡ ev g u) → ∮ f ≡ ∮ g
      ∮-add     : ∀ f g → ∮ (f ⊕ g) ≡ ∮ f ⊹ ∮ g
      ∮-scale   : ∀ a f → ∮ (a • f) ≡ a ⊙ ∮ f
      ∮-flip    : ∀ f → ∮ (flip f) ≡ ∮ f
      ∮-absd    : ∀ e → ∮ (absd e) ≡ four ⊙ ℓ e

  module Laws (D : DistribOverSum G S) (M : ScaleMul G S) (I : CircleIntegral) where
    open CircleIntegral I

    -- Cancellation in the group: x + x ≡ x gives x ≡ 0.
    idem⇒0 : ∀ {x} → x ⊹ x ≡ x → x ≡ 0#
    idem⇒0 {x} eq = sym (trans (sym (+-inverseʳ x))
      (trans (cong (_⊹ - x) (sym eq))
        (trans (+-assoc x x (- x)) (trans (cong (x ⊹_) (+-inverseʳ x)) (+-identityʳ x)))))

    ⊙-zero : ∀ a → a ⊙ 0# ≡ 0#
    ⊙-zero a = idem⇒0 (trans (sym (D a 0# 0#)) (cong (a ⊙_) (+-identityˡ 0#)))

    zero-⊙ : ∀ x → R.0ℚ ⊙ x ≡ 0#
    zero-⊙ x = idem⇒0 (sym (⊙-+ R.0ℚ R.0ℚ x))

    ∮-𝟎 : ∮ 𝟎 ≡ 0#
    ∮-𝟎 = trans (∮-ext (λ u → trans (ev-𝟎 u)
                    (sym (trans (ev-• R.0ℚ 𝟎 u) (cong (R.0ℚ R.*_) (ev-𝟎 u))))))
            (trans (∮-scale R.0ℚ 𝟎) (zero-⊙ (∮ 𝟎)))

    -- Translation invariance: ∮ ⟨c,·⟩ = 0, from the flip law alone.
    translation-invariance : ∀ c → ∮ (lin c) ≡ 0#
    translation-invariance c = trans (halve G S D twice) (⊙-zero R.½)
      where
      cancels : ∀ u → ev (lin c ⊕ flip (lin c)) u ≡ ev 𝟎 u
      cancels u = trans (ev-⊕ (lin c) (flip (lin c)) u)
        (trans (cong₂ R._+_ (ev-lin c u) (trans (ev-flip (lin c) u) (ev-lin c (neg u))))
          (trans (lem u c) (sym (ev-𝟎 u))))
        where
        lem : ∀ u c → dot u c R.+ dot (neg u) c ≡ R.0ℚ
        lem (u₁ , u₂) (c₁ , c₂) = lem′ u₁ u₂ c₁ c₂
          where
          lem′ : ∀ u₁ u₂ c₁ c₂ → (u₁ R.* c₁ R.+ u₂ R.* c₂) R.+ ((R.- u₁) R.* c₁ R.+ (R.- u₂) R.* c₂) ≡ R.0ℚ
          lem′ = solve-∀
      twice : ∮ (lin c) ⊹ ∮ (lin c) ≡ 0#
      twice = trans (cong (∮ (lin c) ⊹_) (sym (∮-flip (lin c))))
                (trans (sym (∮-add (lin c) (flip (lin c)))) (trans (∮-ext cancels) ∮-𝟎))

    -- Perimeter as a sum of lengths.
    perF : List Vec → Carrier
    perF []       = 0#
    perF (e ∷ es) = ℓ e ⊹ perF es

    Wd : List Vec → Integrand
    Wd []       = 𝟎
    Wd (e ∷ es) = absd e ⊕ Wd es

    ev-Wd : ∀ es u → ev (Wd es) u ≡ absSum (map (dot u) es)
    ev-Wd []       u = ev-𝟎 u
    ev-Wd (e ∷ es) u = trans (ev-⊕ (absd e) (Wd es) u) (cong₂ R._+_ (ev-absd e u) (ev-Wd es u))

    ∮-Wd : ∀ es → ∮ (Wd es) ≡ four ⊙ perF es
    ∮-Wd []       = trans ∮-𝟎 (sym (⊙-zero _))
    ∮-Wd (e ∷ es) = trans (∮-add (absd e) (Wd es))
      (trans (cong₂ _⊹_ (∮-absd e) (∮-Wd es)) (sym (D _ (ℓ e) (perF es))))

    -- Theorem. ∮ h_P = Σ ℓ(eᵢ), whatever the base vertex.
    mean-width-integral : ∀ P p → ∮ (supp P p) ≡ perF (edges P)
    mean-width-integral P p = trans (halve G S D twice)
      (trans (cong (R.½ ⊙_) (M R.½ c4 per))
        (trans (M R.½ (R.½ R.* c4) per) (⊙-one per)))
      where
      c4 = four
      per = perF (edges P)
      g = supp P p
      pointwise : ∀ u → ev (g ⊕ flip g) u ≡ ev (R.½ • Wd (edges P)) u
      pointwise u = trans (ev-⊕ g (flip g) u)
        (trans (cong₂ R._+_ (ev-supp P p u) (trans (ev-flip g u) (ev-supp P p (neg u))))
          (trans (width-identity P p u)
            (sym (trans (ev-• R.½ (Wd (edges P)) u) (cong (R.½ R.*_) (ev-Wd (edges P) u))))))
      twice : ∮ g ⊹ ∮ g ≡ R.½ ⊙ (c4 ⊙ per)
      twice = trans (cong (∮ g ⊹_) (sym (∮-flip g)))
                (trans (sym (∮-add g (flip g)))
                  (trans (∮-ext pointwise)
                    (trans (∮-scale R.½ (Wd (edges P))) (cong (R.½ ⊙_) (∮-Wd (edges P))))))

    -- Theorem (bridge). ½ ⊙ ∮ h_P = ½ ⊙ perimeter.
    bridge : ∀ P p → R.½ ⊙ ∮ (supp P p) ≡ R.½ ⊙ perF (edges P)
    bridge P p = cong (R.½ ⊙_) (mean-width-integral P p)

    -- Corollary. The integral does not depend on the base vertex.
    base-independent : ∀ P p q → ∮ (supp P p) ≡ ∮ (supp P q)
    base-independent P p q = trans (mean-width-integral P p) (sym (mean-width-integral P q))
