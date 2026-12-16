{-# OPTIONS --safe --without-K #-}
-- Footprint injectivity for multiplicity codes over unit-separated grids (two variables).
-- Setting: nodes `as` (s of them, unit differences), multiplicity r, D = r·s. A bivariate polynomial
-- P = Σ_{e₁,e₂ < D} v e₁ e₂ · X^{e₁} Y^{e₂} of total degree < k has the Hasse jet of order (i₁, i₂) at the node pair (a₁, a₂)
--     Σ v e₁ e₂ · J(i₁,a₁; e₁) · J(i₂,a₂; e₂),     J(i,a; e) = coeff (taylor a Xᵉ) i.
-- Theorem (`footprint-injective`): if k ≤ s·N, N ≤ r, and all jets of total order i₁ + i₂ < N vanish at all node pairs,
-- then P = 0. With N = r this is the injectivity of the code map on polynomials of total degree < k ≤ s·r.
-- Proof: expand each monomial in the mixed-radix basis G^u X^v (monic of degree u·s + v), obtaining coefficients w
-- supported on u₁ + u₂ < N (degree bound), apply `Arithmetic.MixedRadixJets.bivariate-injective-below`, and map back.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MultiplicityFootprint {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; coeff; _≈ₚ_; at; ≈-refl; X)
open import Polynomial.ListTaylor R using (taylor; pow; plus; compose-cong)
open import Polynomial.UnitNodeVanishing R using (Sep; Lt)
open import Polynomial.MixedRadixBasis R using (Monic; mrb; mrb-monic; Monic-deg)
open import Polynomial.MonicBasisExpansion R using (taylor-lincomb)
open import Polynomial.MonomialExpansion R using (Facts; monomial-coefficients; monomial-coefficients-facts; kron; kron-refl; kron-neq)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; bipush; sumN-single; sumN-zero)
import Arithmetic.MixedRadixJets R as MJ
open CommutativeRing R using (semiring; Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _/_; _%_)
import Data.Nat.DivMod as DM
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; remQuot; combine; fromℕ<)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; _∷_; length; lookup)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Nat.Divisibility using (divides-refl)
open import Relation.Nullary using (Dec; yes; no)
open import Function.Base using (case_of_)
import Relation.Binary.PropositionalEquality as ≡

module _ (a₀ : Carrier) (as′ : List Carrier) (sep : Sep (a₀ ∷ as′)) (r : ℕ) where

  as = a₀ ∷ as′
  s = length as
  D = r ℕ.* s

  -- The basis, indexed by the degree d = u·s + v.
  bas : ℕ → Poly
  bas d = mrb (d / s) (d % s) as

  bas-monic : ∀ d → Monic d (bas d)
  bas-monic d = Monic-deg {p = bas d} (≡.sym (DM.m≡m%n+[m/n]*n d s)) (mrb-monic as (d / s) (d % s))

  -- The degree of the column (u, v) is u·s + v, and its digits are (u, v).
  degree : Fin r → Fin s → ℕ
  degree u v = toℕ (combine u v)

  degree-eq : ∀ u v → degree u v ≡.≡ toℕ v ℕ.+ toℕ u ℕ.* s
  degree-eq u v = ≡.trans (FP.toℕ-combine u v) (≡.trans (NP.+-comm (s ℕ.* toℕ u) (toℕ v)) (≡.cong (toℕ v ℕ.+_) (NP.*-comm s (toℕ u))))

  digit-quot : ∀ u v → degree u v / s ≡.≡ toℕ u
  digit-quot u v = ≡.trans (≡.cong (_/ s) (≡.trans (degree-eq u v) (NP.+-comm (toℕ v) (toℕ u ℕ.* s))))
    (≡.trans (DM.+-distrib-/-∣ˡ (toℕ v) {s} (divides-refl (toℕ u)))
      (≡.trans (≡.cong₂ ℕ._+_ (DM.m*n/n≡m (toℕ u) s) (DM.m<n⇒m/n≡0 (FP.toℕ<n v))) (NP.+-identityʳ (toℕ u))))

  digit-rem : ∀ u v → degree u v % s ≡.≡ toℕ v
  digit-rem u v = ≡.trans (≡.cong (_% s) (degree-eq u v)) (≡.trans (DM.[m+kn]%n≡m%n (toℕ v) (toℕ u) s) (DM.m<n⇒m%n≡m (FP.toℕ<n v)))

  Φ : Matrix D D
  Φ = MJ.Φ as sep r

  level : Fin D → ℕ
  level = MJ.level as sep r

  -- The order-(level ρ) jet at the node of row ρ.
  jet : Fin D → Poly → Carrier
  jet ρ p = coeff (taylor (lookup as (proj₂ (remQuot {r} s ρ))) p) (level ρ)

  bas-digits : ∀ κ → bas (toℕ κ) ≡.≡ mrb (toℕ (proj₁ (remQuot {r} s κ))) (toℕ (proj₂ (remQuot {r} s κ))) as
  bas-digits κ = ≡.subst (λ z → bas (toℕ z) ≡.≡ mrb (toℕ u) (toℕ v) as) (FP.combine-remQuot {r} s κ)
    (≡.cong₂ (λ x y → mrb x y as) (digit-quot u v) (digit-rem u v))
    where
    u = proj₁ (remQuot {r} s κ)
    v = proj₂ (remQuot {r} s κ)

  Φ-bas : ∀ ρ κ → Φ ρ κ ≡.≡ jet ρ (bas (toℕ κ))
  Φ-bas ρ κ = ≡.sym (≡.cong (jet ρ) (bas-digits κ))

  level-quot : ∀ κ → level κ ≡.≡ toℕ κ / s
  level-quot κ = ≡.sym (≡.subst (λ z → toℕ z / s ≡.≡ toℕ u) (FP.combine-remQuot {r} s κ) (digit-quot u v))
    where
    u = proj₁ (remQuot {r} s κ)
    v = proj₂ (remQuot {r} s κ)

  -- Coefficients of the monomials in the basis.
  C : ℕ → ℕ → Carrier
  C = monomial-coefficients bas D (λ d _ → bas-monic d)

  C-facts : ∀ e → e < D → Facts bas D (λ d _ → bas-monic d) e (C e)
  C-facts = monomial-coefficients-facts bas D (λ d _ → bas-monic d)

  jet-mono : ∀ ρ e → e < D → jet ρ (pow X e) ≈ sumN D (λ d → C e d * jet ρ (bas d))
  jet-mono ρ e e<D = trans (at (compose-cong (plus (lookup as (proj₂ (remQuot {r} s ρ)))) (proj₁ (C-facts e e<D))) (level ρ))
    (taylor-lincomb (lookup as (proj₂ (remQuot {r} s ρ))) D (C e) bas (level ρ))

  ----------------------------------------------------------------------
  -- Bounded sums and sums over Fin.

  sumN-head : ∀ n (f : ℕ → Carrier) → sumN (suc n) f ≈ f 0 + sumN n (λ i → f (suc i))
  sumN-head zero f = trans (CommutativeRing.+-identityˡ R _) (sym (CommutativeRing.+-identityʳ R _))
  sumN-head (suc n) f = trans (CommutativeRing.+-cong R (sumN-head n f) refl) (CommutativeRing.+-assoc R _ _ _)

  sumN-fin : ∀ n (f : ℕ → Carrier) → sumN n f ≈ sum {n} (λ i → f (toℕ i))
  sumN-fin zero f = refl
  sumN-fin (suc n) f = trans (sumN-head n f) (CommutativeRing.+-cong R refl (sumN-fin n (λ i → f (suc i))))

  -- Coordinates of Σ_e v e X^{e₁} Y^{e₂} in the mixed-radix basis.
  W : (ℕ → ℕ → Carrier) → ℕ → ℕ → Carrier
  W v d₁ d₂ = sumN D (λ e₁ → sumN D (λ e₂ → (C e₁ d₁ * C e₂ d₂) * v e₁ e₂))

  -- The jets of order (level ρ₁, level ρ₂) of the polynomial, in the two coordinate systems.
  jets-in-basis : ∀ (v : ℕ → ℕ → Carrier) ρ₁ ρ₂ →
    sumN D (λ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * v e₁ e₂))
    ≈ sum {D} (λ κ₁ → sum {D} (λ κ₂ → (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * W v (toℕ κ₁) (toℕ κ₂)))
  jets-in-basis v ρ₁ ρ₂ = trans
    (sumN-cong D (λ e₁ lt₁ → sumN-cong D (λ e₂ lt₂ → CommutativeRing.*-cong R (CommutativeRing.*-cong R (jet-mono ρ₁ e₁ lt₁) (jet-mono ρ₂ e₂ lt₂)) refl)))
    (trans (bipush D C (λ d → jet ρ₁ (bas d)) (λ d → jet ρ₂ (bas d)) v)
      (trans (sumN-fin D _) (sum-cong-≋ (λ κ₁ → trans (sumN-fin D _)
        (sum-cong-≋ (λ κ₂ → CommutativeRing.*-cong R (CommutativeRing.*-cong R (CommutativeRing.reflexive R (≡.sym (Φ-bas ρ₁ κ₁))) (CommutativeRing.reflexive R (≡.sym (Φ-bas ρ₂ κ₂)))) refl))))))
