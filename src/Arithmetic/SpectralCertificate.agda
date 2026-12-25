{-# OPTIONS --safe --without-K #-}
-- Minimal Spectral Certificate (MSC) for the two-cut crossing bound.
--
-- Everything here is CONDITIONAL on named hypotheses; no model is constructed.
--   * Not claimed: existence of a certificate (spectral existence, L1/L8) and
--     the unconditional sharpness of the crossing exponent (Theorem 1.2).
--   * `NetworkFactorization` is a HYPOTHESIS: the claim that each summand of
--     bounded cut rank restricts from a network of wires with saving g is
--     asserted, not proved, in the source report.
--   * L6 (φ E_ab(q) = q^d) is NOT derived: no Archimedean approximation
--     interface is stated. Instead `wire-lower` / `wire-upper` bound φ of the
--     wire tensor of dimension 2^k directly, as hypotheses.
--
-- Price φ and ⊕-subadditivity come from `Arithmetic.PriceGap.Price`;
-- E is the 2^x stand-in `PriceGap.Exp`. The two-cut decomposition T = A + B
-- enters only as the restriction `target ≼ a ⊕ b` (no tensor model is used,
-- so Tensor.PartialTranspose is not imported). `CrossingGeometry.crossing-max`
-- is not needed: the saving g per summand is supplied by NetworkFactorization.
--
-- Signatures:
--   target-lower   : E (kx*dx + ky*dy) ≤ φ (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky)
--   crossing-lower-bound : … → c * N ≤ t+u        (g*(t+u) ≡ N, 0 < t+u)
--   no-decomposition     : t+u < c*N → ¬ (decomposition with both ranks ≤ R)
-- Source: ATG spectral-plane report §1.4 (threshold n > (t+u)/(a−ρ)²).
module Arithmetic.SpectralCertificate where

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (_|>_; id)
open import Data.Rational.Base using (½; -_; _/_)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (subst)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; ↥_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂)
open import Relation.Nullary using (¬_)
open import Arithmetic.PriceGap

natℚ : ℕ → ℚ
natℚ k = (+ k) / 1

Site : Set
Site = Fin 8

record SpectralCertificate (P : Price) (X : Exp) : Set₁ where
  open Price P
  open Exp X
  field
    _⊠_  : T → T → T
    unit : T
    φ-mult : ∀ x y → φ (x ⊠ y) ≡ φ x * φ y
    φ-unit : φ unit ≡ 1ℚ
    -- wire tensor E_ab(2^k) of dimension 2^k between sites a, b
    wire   : Site → Site → ℕ → T
    dist   : Site → Site → ℚ
    Diagonal : Site → Site → Set
    NetWire  : Site → Site → Set
    wire-lower : ∀ {a b} → Diagonal a b → ∀ k → E (natℚ k * dist a b) ≤ φ (wire a b k)
    wire-upper : ∀ {a b} → NetWire a b  → ∀ k → φ (wire a b k) ≤ E (natℚ k * dist a b)

module _ {P : Price} {X : Exp} (C : SpectralCertificate P X) where
  open Price P
  open Exp X
  open SpectralCertificate C

  sq-nonneg : ∀ h → 0ℚ ≤ h * h
  sq-nonneg h with Q.≤-total 0ℚ h
  ... | inj₁ 0≤h = Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ h)))
                     (Q.*-monoˡ-≤-nonNeg h {{nonNegative 0≤h}} 0≤h)
  ... | inj₂ h≤0 = Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ (- h))))
                     (Q.≤-trans (Q.*-monoˡ-≤-nonNeg (- h) {{nonNegative -h≥0}} -h≥0)
                                (Q.≤-reflexive neg))
    where
      -h≥0 : 0ℚ ≤ - h
      -h≥0 = Q.neg-antimono-≤ h≤0
      neg : (- h) * (- h) ≡ h * h
      neg = negsq h
        where negsq : ∀ z → (- z) * (- z) ≡ z * z
              negsq = solve-∀
  -- E is nonnegative: E x = E(x/2)².
  E-nonneg : ∀ x → 0ℚ ≤ E x
  E-nonneg x = Q.≤-trans (sq-nonneg (E h)) (Q.≤-reflexive (trans (sym (E-add h h)) (cong E half)))
    where
      h = x * ½
      half : h + h ≡ x
      half = hf x
        where hf : ∀ z → z * ½ + z * ½ ≡ z
              hf = solve-∀

  -- Lower bound for a product of two wires (both diagonals).
  target-lower : ∀ {a b a′ b′} → Diagonal a b → Diagonal a′ b′ → ∀ kx ky →
    E (natℚ kx * dist a b + natℚ ky * dist a′ b′) ≤ φ (wire a b kx ⊠ wire a′ b′ ky)
  target-lower {a} {b} {a′} {b′} da da′ kx ky =
    Q.≤-trans (Q.≤-reflexive (E-add (natℚ kx * dist a b) (natℚ ky * dist a′ b′)))
    (Q.≤-trans (Q.≤-trans (Q.*-monoʳ-≤-nonNeg (E (natℚ ky * dist a′ b′)) {{nonNegative (E-nonneg _)}}
                              (wire-lower da kx))
                          (Q.*-monoˡ-≤-nonNeg (φ (wire a b kx)) {{nonNegative (Q.≤-trans (E-nonneg _) (wire-lower da kx))}}
                              (wire-lower da′ ky)))
               (Q.≤-reflexive (sym (φ-mult _ _))))

-- HYPOTHESIS (unproved in the source): every decomposition target ≼ a ⊕ b into
-- summands of cut rank ≤ R restricts from a wire network, so each summand
-- has price ≤ E (c*(L−g)). `RankA`, `RankB` measure rank across the two cuts.
NetworkFactorization : (P : Price) (X : Exp) → (RankA RankB : Price.T P → ℕ → Set) →
  Price.T P → ℕ → ℚ → ℚ → ℚ → Set
NetworkFactorization P X RankA RankB target R c L g =
  ∀ {a b} → Price._≼_ P target (Price._⊕_ P a b) → RankA a R → RankB b R →
  Price.φ P a ≤ Exp.E X (c * (L - g)) × Price.φ P b ≤ Exp.E X (c * (L - g))

module _ {P : Price} {X : Exp} (C : SpectralCertificate P X) where
  open Price P
  open Exp X
  open SpectralCertificate C

  -- Main bound: a decomposition target = a + b with both cut ranks ≤ R forces
  -- c*N ≤ t+u, where g*(t+u) = N and L = kx*d(x⁺,x⁻) + ky*d(y⁺,y⁻) with c = 1
  -- scaled into kx, ky (so kx = n t, ky = n u, c = 1 and g = n g₁ are allowed).
  crossing-lower-bound : ∀ {RankA RankB : T → ℕ → Set} {R : ℕ}
    {x⁺ x⁻ y⁺ y⁻ : Site} (dx : Diagonal x⁺ x⁻) (dy : Diagonal y⁺ y⁻) (kx ky : ℕ)
    (c g t+u N : ℚ) {a b : T} →
    NetworkFactorization P X RankA RankB (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky) R c
        (natℚ kx * dist x⁺ x⁻ + natℚ ky * dist y⁺ y⁻) g →
    c ≡ 1ℚ → 0ℚ < t+u → g * t+u ≡ N →
    (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky) ≼ (a ⊕ b) → RankA a R → RankB b R →
    c * N ≤ t+u
  crossing-lower-bound {R = R} {x⁺} {x⁻} {y⁺} {y⁻} dx dy kx ky c g t+u N {a} {b} nf c1 pos gdef dec ra rb =
    threshold P X c L g t+u N pos gdef lo′ dec (proj₁ s) (proj₂ s)
    where
      L = natℚ kx * dist x⁺ x⁻ + natℚ ky * dist y⁺ y⁻
      s = nf dec ra rb
      lo′ = subst (λ z → E (z * L) ≤ φ (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky)) (sym c1) (subst (λ z → E z ≤ φ (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky)) (sym (Q.*-identityˡ L)) (target-lower C dx dy kx ky))

  no-decomposition : ∀ {RankA RankB : T → ℕ → Set} {R : ℕ}
    {x⁺ x⁻ y⁺ y⁻ : Site} (dx : Diagonal x⁺ x⁻) (dy : Diagonal y⁺ y⁻) (kx ky : ℕ)
    (c g t+u N : ℚ) →
    NetworkFactorization P X RankA RankB (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky) R c
        (natℚ kx * dist x⁺ x⁻ + natℚ ky * dist y⁺ y⁻) g →
    c ≡ 1ℚ → 0ℚ < t+u → g * t+u ≡ N → t+u < c * N →
    ∀ {a b} → (wire x⁺ x⁻ kx ⊠ wire y⁺ y⁻ ky) ≼ (a ⊕ b) → ¬ (RankA a R × RankB b R)
  no-decomposition {RankA} {RankB} {R} {x⁺} {x⁻} {y⁺} {y⁻} dx dy kx ky c g t+u N nf c1 pos gdef lt dec (ra , rb) =
    Q.≤⇒≯ (crossing-lower-bound {RankA = RankA} {RankB = RankB} dx dy kx ky c g t+u N nf c1 pos gdef dec ra rb) lt
