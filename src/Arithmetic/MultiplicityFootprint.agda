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
open import Polynomial.BoundedSum R using (sumN; sumN-cong; bipush; sumN-single; sumN-zero; sumN-scale; sumN-scaleʳ; sumN-ext)
import Polynomial.IntegerSolver R as RS
open import Finite.BoundedSumFin R using (sumN-fin)
import Arithmetic.MixedRadixJets R as MJ
open CommutativeRing R using (commutativeSemiring; semiring; zeroˡ; zeroʳ; Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ)
open import Matrix.Kronecker commutativeSemiring using (power)
open import LinearAlgebra.LevelTriangular R using (Triangular)
open import LinearAlgebra.LevelTriangularPower R using (powerLevel)
open import LinearAlgebra.PowerFootprint R using (mulVec; power-footprint-injective)
open import LinearAlgebra.SquareInverse R using (left⇒right)
import LinearAlgebra.PowerFootprintRank R as PFR
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _/_; _%_; _∸_; _^_)
import Data.Nat.DivMod as DM
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; remQuot; combine; fromℕ<)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; _∷_; length; lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Polynomial.DualFunctional R using (monomial-expansion-of)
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

  ----------------------------------------------------------------------
  -- Support: a polynomial of total degree < k has mixed-radix coordinates supported on d₁ + d₂ < k.

  triangular : ∀ e d → e < d → d < D → e < D → C e d ≈ 0#
  triangular e d e<d d<D e<D = proj₁ (proj₂ (C-facts e e<D)) d e<d d<D

  W-support : ∀ k (v : ℕ → ℕ → Carrier) → (∀ e₁ e₂ → k ≤ e₁ ℕ.+ e₂ → v e₁ e₂ ≈ 0#) →
    ∀ d₁ d₂ → d₁ < D → d₂ < D → k ≤ d₁ ℕ.+ d₂ → W v d₁ d₂ ≈ 0#
  W-support k v vz d₁ d₂ d₁<D d₂<D k≤ = sumN-zero D _ (λ e₁ e₁<D → sumN-zero D _ (λ e₂ e₂<D → term e₁ e₂ e₁<D e₂<D))
    where
    term : ∀ e₁ e₂ → e₁ < D → e₂ < D → (C e₁ d₁ * C e₂ d₂) * v e₁ e₂ ≈ 0#
    term e₁ e₂ e₁<D e₂<D = by (k NP.≤? (e₁ ℕ.+ e₂))
      where
      zr : ∀ {x y} → y ≈ 0# → x * y ≈ 0#
      zr y0 = trans (CommutativeRing.*-cong R refl y0) (zeroʳ _)
      zl : ∀ {x y} → x ≈ 0# → x * y ≈ 0#
      zl x0 = trans (CommutativeRing.*-cong R x0 refl) (zeroˡ _)
      by : Dec (k ≤ e₁ ℕ.+ e₂) → _
      by (yes ke) = zr (vz e₁ e₂ ke)
      by (no ¬ke) = zl (cases (e₁ NP.<? d₁))
        where
        small : e₁ ℕ.+ e₂ < d₁ ℕ.+ d₂
        small = NP.<-≤-trans (NP.≰⇒> ¬ke) k≤
        cases : Dec (e₁ < d₁) → C e₁ d₁ * C e₂ d₂ ≈ 0#
        cases (yes lt) = zl (triangular e₁ d₁ lt d₁<D e₁<D)
        cases (no ¬lt) = zr (triangular e₂ d₂ (NP.≰⇒> (λ d₂≤e₂ → NP.<⇒≱ small (NP.+-mono-≤ (NP.≮⇒≥ ¬lt) d₂≤e₂))) d₂<D e₂<D)

  ----------------------------------------------------------------------
  -- Main theorem.

  -- If the jets of order below N vanish, the mixed-radix coordinates vanish.
  W-zero : ∀ k N (v : ℕ → ℕ → Carrier) → k ≤ s ℕ.* N →
    (∀ e₁ e₂ → k ≤ e₁ ℕ.+ e₂ → v e₁ e₂ ≈ 0#) →
    (∀ ρ₁ ρ₂ → level ρ₁ ℕ.+ level ρ₂ < N →
      sumN D (λ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * v e₁ e₂)) ≈ 0#) →
    ∀ d₁ d₂ → d₁ < D → d₂ < D → W v d₁ d₂ ≈ 0#
  W-zero k N v k≤sN vz hyp d₁ d₂ d₁<D d₂<D = ≡.subst₂ (λ x y → W v x y ≈ 0#) (FP.toℕ-fromℕ< d₁<D) (FP.toℕ-fromℕ< d₂<D)
    (at-fin (fromℕ< d₁<D) (fromℕ< d₂<D))
    where
    at-fin : ∀ κ₁ κ₂ → W v (toℕ κ₁) (toℕ κ₂) ≈ 0#
    at-fin κ₁ κ₂ = by (level κ₁ ℕ.+ level κ₂ NP.<? N)
      where
      by : Dec (level κ₁ ℕ.+ level κ₂ < N) → _
      by (yes lt) = MJ.bivariate-injective-below as sep r N (λ x y → W v (toℕ x) (toℕ y))
        (λ ρ₁ ρ₂ lt → trans (sym (jets-in-basis v ρ₁ ρ₂)) (hyp ρ₁ ρ₂ lt)) κ₁ κ₂ lt
      by (no ¬lt) = W-support k v vz (toℕ κ₁) (toℕ κ₂) (FP.toℕ<n κ₁) (FP.toℕ<n κ₂)
        (NP.≤-trans k≤sN (NP.≤-trans (NP.≤-reflexive (NP.*-comm s N)) (NP.≤-trans (NP.*-monoˡ-≤ s (NP.≮⇒≥ ¬lt))
          (NP.≤-trans (NP.≤-reflexive (NP.*-distribʳ-+ s (level κ₁) (level κ₂)))
            (NP.+-mono-≤ (≡.subst (λ x → x ℕ.* s ℕ.≤ toℕ κ₁) (≡.sym (level-quot κ₁)) (DM.m/n*n≤m (toℕ κ₁) s))
                         (≡.subst (λ x → x ℕ.* s ℕ.≤ toℕ κ₂) (≡.sym (level-quot κ₂)) (DM.m/n*n≤m (toℕ κ₂) s)))))))

  -- Recover the monomial coefficients from the mixed-radix coordinates.
  v-from-W : ∀ (v : ℕ → ℕ → Carrier) → (∀ d₁ d₂ → d₁ < D → d₂ < D → W v d₁ d₂ ≈ 0#) →
    ∀ e₁ e₂ → e₁ < D → e₂ < D → v e₁ e₂ ≈ 0#
  v-from-W v Wz e₁′ e₂′ e₁′<D e₂′<D = trans (sym collapse) (trans (bipush D C (λ d → coeff (bas d) e₁′) (λ d → coeff (bas d) e₂′) v)
    (sumN-zero D _ (λ d₁ d₁<D → sumN-zero D _ (λ d₂ d₂<D → trans (CommutativeRing.*-cong R refl (Wz d₁ d₂ d₁<D d₂<D)) (zeroʳ _)))))
    where
    open CommutativeRing R using (*-cong; *-identityʳ; *-identityˡ)
    inner : ∀ e₁ → e₁ < D → sumN D (λ e₂ → (kron e₁ e₁′ * kron e₂ e₂′) * v e₁ e₂) ≈ kron e₁ e₁′ * v e₁ e₂′
    inner e₁ _ = trans (sumN-single D _ e₂′ e₂′<D (λ e₂ _ ne → trans (*-cong (trans (*-cong refl (kron-neq e₂ e₂′ ne)) (zeroʳ _)) refl) (zeroˡ _)))
      (trans (*-cong (trans (*-cong refl (kron-refl e₂′)) (*-identityʳ _)) refl) refl)
    collapse : sumN D (λ e₁ → sumN D (λ e₂ → (sumN D (λ d → C e₁ d * coeff (bas d) e₁′) * sumN D (λ d → C e₂ d * coeff (bas d) e₂′)) * v e₁ e₂)) ≈ v e₁′ e₂′
    collapse = trans (sumN-cong D (λ e₁ e₁<D → sumN-cong D (λ e₂ e₂<D → *-cong (*-cong (proj₂ (proj₂ (C-facts e₁ e₁<D)) e₁′) (proj₂ (proj₂ (C-facts e₂ e₂<D)) e₂′)) refl)))
      (trans (sumN-cong D inner)
        (trans (sumN-single D _ e₁′ e₁′<D (λ e₁ _ ne → trans (*-cong (kron-neq e₁ e₁′ ne) refl) (zeroˡ _)))
          (trans (*-cong (kron-refl e₁′) refl) (*-identityˡ _))))

  -- Footprint injectivity: a bivariate polynomial of total degree < k ≤ s·N whose Hasse jets of total order < N
  -- vanish at all node pairs is zero.
  footprint-injective : ∀ k N (v : ℕ → ℕ → Carrier) → k ≤ s ℕ.* N →
    (∀ e₁ e₂ → k ≤ e₁ ℕ.+ e₂ → v e₁ e₂ ≈ 0#) →
    (∀ ρ₁ ρ₂ → level ρ₁ ℕ.+ level ρ₂ < N →
      sumN D (λ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * v e₁ e₂)) ≈ 0#) →
    ∀ e₁ e₂ → e₁ < D → e₂ < D → v e₁ e₂ ≈ 0#
  footprint-injective k N v k≤ vz hyp = v-from-W v (W-zero k N v k≤ vz hyp)

  ----------------------------------------------------------------------
  -- Exact rank: the image of the jet map on polynomials of total degree < k has the independent spanning family
  -- { Φ(·,κ₁) ⊗ Φ(·,κ₂) : deg κ₁ + deg κ₂ < k, level κ₁ + level κ₂ < N }, one vector per footprint monomial.

  sel : ∀ {A B : Set} → (ℕ → ℕ → Carrier) → ℕ → ℕ → Dec A → Dec B → Carrier
  sel v d₁ d₂ (yes _) (yes _) = W v d₁ d₂
  sel v d₁ d₂ _ _ = 0#

  -- Coordinates restricted to the footprint.
  wfp : ℕ → ℕ → (ℕ → ℕ → Carrier) → Fin D → Fin D → Carrier
  wfp k N v κ₁ κ₂ = sel v (toℕ κ₁) (toℕ κ₂) (toℕ κ₁ ℕ.+ toℕ κ₂ NP.<? k) (level κ₁ ℕ.+ level κ₂ NP.<? N)

  Φ-off : ∀ N ρ₁ ρ₂ κ₁ κ₂ → level ρ₁ ℕ.+ level ρ₂ < N → N ≤ level κ₁ ℕ.+ level κ₂ → Φ ρ₁ κ₁ * Φ ρ₂ κ₂ ≈ 0#
  Φ-off N ρ₁ ρ₂ κ₁ κ₂ lt ge = by (level ρ₁ NP.<? level κ₁)
    where
    tri = MJ.triangular as sep r
    by : Dec (level ρ₁ < level κ₁) → _
    by (yes l₁) = trans (CommutativeRing.*-cong R (tri ρ₁ κ₁ l₁) refl) (zeroˡ _)
    by (no ¬l₁) = trans (CommutativeRing.*-cong R refl (tri ρ₂ κ₂ l₂)) (zeroʳ _)
      where
      l₂ : level ρ₂ < level κ₂
      l₂ = NP.≰⇒> (λ le₂ → NP.<⇒≱ (NP.<-≤-trans lt ge) (NP.+-mono-≤ (NP.≮⇒≥ ¬l₁) le₂))

  jets-footprint : ∀ k N (v : ℕ → ℕ → Carrier) → (∀ e₁ e₂ → k ≤ e₁ ℕ.+ e₂ → v e₁ e₂ ≈ 0#) → ∀ ρ₁ ρ₂ → level ρ₁ ℕ.+ level ρ₂ < N →
    sumN D (λ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * v e₁ e₂))
    ≈ sum {D} (λ κ₁ → sum {D} (λ κ₂ → (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * wfp k N v κ₁ κ₂))
  jets-footprint k N v vz ρ₁ ρ₂ lt = trans (jets-in-basis v ρ₁ ρ₂)
    (sum-cong-≋ {D} (λ κ₁ → sum-cong-≋ {D} (λ κ₂ → term κ₁ κ₂)))
    where
    term : ∀ κ₁ κ₂ → (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * W v (toℕ κ₁) (toℕ κ₂) ≈ (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * wfp k N v κ₁ κ₂
    term κ₁ κ₂ = by (toℕ κ₁ ℕ.+ toℕ κ₂ NP.<? k) (level κ₁ ℕ.+ level κ₂ NP.<? N)
      where
      by : (a : Dec (toℕ κ₁ ℕ.+ toℕ κ₂ < k)) (b : Dec (level κ₁ ℕ.+ level κ₂ < N)) →
        (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * W v (toℕ κ₁) (toℕ κ₂) ≈ (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * sel v (toℕ κ₁) (toℕ κ₂) a b
      by (yes _) (yes _) = refl
      by (no ¬a) _ = CommutativeRing.*-cong R refl (W-support k v vz (toℕ κ₁) (toℕ κ₂) (FP.toℕ<n κ₁) (FP.toℕ<n κ₂) (NP.≮⇒≥ ¬a))
      by (yes _) (no ¬b) = trans (CommutativeRing.*-cong R (Φ-off N ρ₁ ρ₂ κ₁ κ₂ lt (NP.≮⇒≥ ¬b)) refl)
        (trans (zeroˡ _) (sym (zeroʳ _)))

  jet-bas : ∀ ρ d → d < D → sumN D (λ e → jet ρ (pow X e) * coeff (bas d) e) ≈ jet ρ (bas d)
  jet-bas ρ d d<D = trans (sumN-ext (suc d) D _ d<D (λ e se≤e _ → trans (CommutativeRing.*-cong R refl (Monic.below (bas-monic d) e se≤e)) (zeroʳ _)))
    (trans (sumN-cong (suc d) (λ e _ → CommutativeRing.*-comm R _ _))
      (sym (trans (at (compose-cong (plus a) (monomial-expansion-of (suc d) (bas d) (Monic.below (bas-monic d)))) (level ρ))
        (taylor-lincomb a (suc d) (λ e → coeff (bas d) e) (λ e → pow X e) (level ρ)))))
    where a = lookup as (proj₂ (remQuot {r} s ρ))

  -- The footprint column (d₁, d₂) as a polynomial: b_{d₁}(x) b_{d₂}(y), of total degree d₁ + d₂.
  column : ℕ → ℕ → ℕ → ℕ → Carrier
  column d₁ d₂ e₁ e₂ = coeff (bas d₁) e₁ * coeff (bas d₂) e₂

  column-support : ∀ k d₁ d₂ → d₁ ℕ.+ d₂ < k → ∀ e₁ e₂ → k ≤ e₁ ℕ.+ e₂ → column d₁ d₂ e₁ e₂ ≈ 0#
  column-support k d₁ d₂ lt e₁ e₂ ke = by (e₁ NP.≤? d₁)
    where
    by : Dec (e₁ ≤ d₁) → _
    by (no ¬le) = trans (CommutativeRing.*-cong R (Monic.below (bas-monic d₁) e₁ (NP.≰⇒> ¬le)) refl) (zeroˡ _)
    by (yes le₁) = trans (CommutativeRing.*-cong R refl (Monic.below (bas-monic d₂) e₂ (NP.≰⇒> λ le₂ → NP.<⇒≱ lt (NP.≤-trans ke (NP.+-mono-≤ le₁ le₂))))) (zeroʳ _)

  column-jets : ∀ d₁ d₂ → d₁ < D → d₂ < D → ∀ ρ₁ ρ₂ →
    sumN D (λ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * column d₁ d₂ e₁ e₂)) ≈ jet ρ₁ (bas d₁) * jet ρ₂ (bas d₂)
  column-jets d₁ d₂ d₁<D d₂<D ρ₁ ρ₂ = trans (sumN-cong D (λ e₁ _ → inner e₁))
    (trans (sym (sumN-scaleʳ D T (λ e₁ → jet ρ₁ (pow X e₁) * coeff (bas d₁) e₁)))
      (trans (CommutativeRing.*-cong R (jet-bas ρ₁ d₁ d₁<D) refl) (CommutativeRing.*-cong R refl (jet-bas ρ₂ d₂ d₂<D))))
    where
    T = sumN D (λ e₂ → jet ρ₂ (pow X e₂) * coeff (bas d₂) e₂)
    inner : ∀ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * column d₁ d₂ e₁ e₂) ≈ (jet ρ₁ (pow X e₁) * coeff (bas d₁) e₁) * T
    inner e₁ = trans (sumN-cong D (λ e₂ _ → RS.solve 4 (λ a b c d → (a RS.:* b) RS.:* (c RS.:* d) RS.:= (a RS.:* c) RS.:* (b RS.:* d)) refl (jet ρ₁ (pow X e₁)) (jet ρ₂ (pow X e₂)) (coeff (bas d₁) e₁) (coeff (bas d₂) e₂)))
      (sym (sumN-scale D _ (λ e₂ → jet ρ₂ (pow X e₂) * coeff (bas d₂) e₂)))

  -- Exact rank (two variables, jets of total order < N, polynomials of total degree < k):
  --  * spanning:   `jets-footprint`  — the jets of any such polynomial are a combination of the footprint columns;
  --  * realised:   `footprint-column` — each footprint column is the jet vector of a polynomial of total degree < k;
  --  * independent: `footprint-independent` — a combination of footprint columns with vanishing jets is zero.
  -- So the image is free with a basis indexed by { (κ₁, κ₂) : deg κ₁ + deg κ₂ < k, level κ₁ + level κ₂ < N }.
  footprint-column : ∀ k (κ₁ κ₂ : Fin D) → toℕ κ₁ ℕ.+ toℕ κ₂ < k →
    Σ (ℕ → ℕ → Carrier) λ v → (∀ e₁ e₂ → k ≤ e₁ ℕ.+ e₂ → v e₁ e₂ ≈ 0#) ×
      ∀ ρ₁ ρ₂ → sumN D (λ e₁ → sumN D (λ e₂ → (jet ρ₁ (pow X e₁) * jet ρ₂ (pow X e₂)) * v e₁ e₂)) ≈ Φ ρ₁ κ₁ * Φ ρ₂ κ₂
  footprint-column k κ₁ κ₂ lt = column (toℕ κ₁) (toℕ κ₂) , column-support k (toℕ κ₁) (toℕ κ₂) lt
    , λ ρ₁ ρ₂ → trans (column-jets (toℕ κ₁) (toℕ κ₂) (FP.toℕ<n κ₁) (FP.toℕ<n κ₂) ρ₁ ρ₂)
        (CommutativeRing.*-cong R (CommutativeRing.reflexive R (≡.sym (Φ-bas ρ₁ κ₁))) (CommutativeRing.reflexive R (≡.sym (Φ-bas ρ₂ κ₂))))

  footprint-independent : ∀ N (w : Fin D → Fin D → Carrier) →
    (∀ ρ₁ ρ₂ → level ρ₁ ℕ.+ level ρ₂ < N → sum {D} (λ κ₁ → sum {D} (λ κ₂ → (Φ ρ₁ κ₁ * Φ ρ₂ κ₂) * w κ₁ κ₂)) ≈ 0#) →
    ∀ κ₁ κ₂ → level κ₁ ℕ.+ level κ₂ < N → w κ₁ κ₂ ≈ 0#
  footprint-independent = MJ.bivariate-injective-below as sep r

  ----------------------------------------------------------------------
  -- Any number k of variables (Kronecker powers, `LinearAlgebra.PowerFootprint`).
  -- A k-variate polynomial is an array v on Fin (D ^ k) of coefficients of monomials X₁^{e₁}⋯X_k^{e_k}
  -- (index = digits e₁,…,e_k via `combine`); the total degree of an index is `powerLevel toℕ k`.

  -- Monomial coordinates of the basis: U κ e = C e κ; their inverse coordinates Ui e κ = coeff (bas κ) e.
  U Ui J : Matrix D D
  U κ e = C (toℕ e) (toℕ κ)
  Ui e κ = coeff (bas (toℕ κ)) (toℕ e)
  J ρ e = jet ρ (pow X (toℕ e))

  J-factors : ∀ ρ e → J ρ e ≈ sum {D} (λ κ → Φ ρ κ * U κ e)
  J-factors ρ e = trans (jet-mono ρ (toℕ e) (FP.toℕ<n e))
    (trans (sumN-fin D (λ d → C (toℕ e) d * jet ρ (bas d)))
      (sum-cong-≋ {D} (λ κ → trans (CommutativeRing.*-comm R _ _) (CommutativeRing.*-cong R (CommutativeRing.reflexive R (≡.sym (Φ-bas ρ κ))) refl))))

  I-diag : ∀ {n} (j : Fin n) → I j j ≈ 1#
  I-diag Fin.zero = refl
  I-diag (Fin.suc j) = I-diag j

  I-off : ∀ {n} (j e : Fin n) → (j ≡.≡ e → ⊥) → I j e ≈ 0#
  I-off Fin.zero Fin.zero ne = ⊥-elim (ne ≡.refl)
  I-off Fin.zero (Fin.suc e) ne = refl
  I-off (Fin.suc j) Fin.zero ne = refl
  I-off (Fin.suc j) (Fin.suc e) ne = I-off j e (λ eq → ne (≡.cong Fin.suc eq))

  I-kron : ∀ (j e : Fin D) → I j e ≈ kron (toℕ e) (toℕ j)
  I-kron j e with j FP.≟ e
  ... | yes ≡.refl = trans (I-diag j) (sym (kron-refl (toℕ j)))
  ... | no ne = trans (I-off j e ne) (sym (kron-neq (toℕ e) (toℕ j) (λ eq → ne (FP.toℕ-injective (≡.sym eq)))))

  Ui-U : Ui · U ≋ I
  Ui-U j e = trans (sum-cong-≋ {D} (λ κ → CommutativeRing.*-comm R _ _))
    (trans (sym (sumN-fin D (λ d → C (toℕ e) d * coeff (bas d) (toℕ j))))
      (trans (proj₂ (proj₂ (C-facts (toℕ e) (FP.toℕ<n e))) (toℕ j)) (sym (I-kron j e))))

  -- Two-sided inverse (`LinearAlgebra.SquareInverse`): the columns of Ui realise the monomial basis of the footprint.
  U-Ui : U · Ui ≋ I
  U-Ui = left⇒right U Ui Ui-U

  U-triangular : Triangular (U ᵀ) toℕ
  U-triangular e κ lt = triangular (toℕ e) (toℕ κ) lt (FP.toℕ<n κ) (FP.toℕ<n e)

  -- k-variate footprint injectivity: total degree < K ≤ s·N and vanishing jets of total order < N give v = 0.
  footprint-injective-power : ∀ k K N (v : Fin (D ^ k) → Carrier) → K ≤ s ℕ.* N →
    (∀ e → K ≤ powerLevel toℕ k e → v e ≈ 0#) →
    (∀ ρ → powerLevel level k ρ < N → mulVec (power k J) v ρ ≈ 0#) → ∀ e → v e ≈ 0#
  footprint-injective-power k K N v K≤ =
    power-footprint-injective level toℕ Φ U Ui J s N K (MJ.triangular as sep r) (λ L _ → MJ.diag-injective as sep r (MJ.cofactors as sep r) L)
      U-triangular (λ ρ e → J-factors ρ e) Ui-U (λ i → NP.≤-trans (NP.≤-reflexive (≡.cong (s ℕ.*_) (level-quot i))) (NP.≤-trans (NP.≤-reflexive (NP.*-comm s _)) (DM.m/n*n≤m (toℕ i) s))) K≤ k v

  -- Ui is degree-triangular: coeff (bas κ) e = 0 for e > κ.
  Ui-triangular : Triangular (Ui ᵀ) toℕ
  Ui-triangular κ e lt = Monic.below (bas-monic (toℕ κ)) (toℕ e) lt

  -- Exact rank for k variables, any degree bound K and jet order N (`LinearAlgebra.PowerFootprintRank`):
  -- the columns Φ^⊗k(·,κ) with total degree < K and total level < N form a basis of the image of the jet map.
  module FootprintRank (N K k : ℕ) = PFR.Rank level toℕ Φ U Ui J N K (MJ.triangular as sep r)
    (λ L _ → MJ.diag-injective as sep r (MJ.cofactors as sep r) L) U-triangular Ui-triangular (λ ρ e → J-factors ρ e) U-Ui k
