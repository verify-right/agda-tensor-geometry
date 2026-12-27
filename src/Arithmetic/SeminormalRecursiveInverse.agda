{-# OPTIONS --safe --without-K #-}
-- The recursive seminormal product is invertible over ℚ, for every partition.
--
-- Each factor of `Arithmetic.SeminormalRecursiveProduct.step` is ratio Δ = Δ/(Δ − 1) with Δ = (R_r − e) + (k − r).  For a box (e, k)
-- added to the rows R = dec ν k of a partition ν and r < k, the row r is at least as long as the row k of ν, so R_r − e ≥ 1, and
-- k − r ≥ 1.  Hence Δ ≥ 2 and ratio Δ has the inverse ν(Δ − 1)/Δ.
--
-- Theorem (`product-rec⁻¹-product-rec`).  For every growth path t, product-rec⁻¹ t · product-rec t = 1, where product-rec⁻¹ is the
-- product of these inverses.  This is the first field of `Arithmetic.SeminormalDet.SwapFormula`.
module Arithmetic.SeminormalRecursiveInverse where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; pred; _∸_; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (_<?_)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.RationalAMGM using (ν; qprod)
open import Arithmetic.YoungDiagram hiding (size)
open import Arithmetic.GrowthPathFilling
open import Arithmetic.SeminormalProduct using (recip; ν-recip; value; value-inverse; qprod-*; qprod-ones)
open import Arithmetic.SeminormalTelescope using (ratio)
open import Arithmetic.SeminormalRecursiveProduct using (step; product-rec)

private variable
  a n : ℕ

-- (Δ − 1)/Δ
ratio⁻¹ : ℕ → ℚ
ratio⁻¹ D = ν (pred D) * recip D

ratio-inverse : ∀ D → 2 ℕ.≤ D → ratio⁻¹ D * ratio D ≡ 1ℚ
ratio-inverse (suc (suc m)) (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) =
  trans (regroup (ν (suc m)) (recip (suc (suc m))) (ν (suc (suc m))) (recip (suc m)))
    (trans (cong₂ _*_ (ν-recip m) (ν-recip (suc m))) (Q.*-identityˡ 1ℚ))
  where
  regroup : ∀ x y z w → (x * y) * (z * w) ≡ (x * w) * (z * y)
  regroup = solve-∀

step⁻¹ : Vec ℕ a → Fin a → ℕ → ℚ
step⁻¹ R k e = qprod (λ r → value (r <? k) (ratio⁻¹ ((lookup R r ∸ e) ℕ.+ (toℕ k ∸ toℕ r))))

step-inverse : ∀ {R : Vec ℕ a} {k : Fin a} e → (∀ r → r Fin.< k → 2 ℕ.≤ (lookup R r ∸ e) ℕ.+ (toℕ k ∸ toℕ r)) → step⁻¹ R k e * step R k e ≡ 1ℚ
step-inverse {R = R} {k} e h = trans (qprod-* f g) (qprod-ones (λ r → value-inverse (r <? k) (ratio⁻¹ (Δ r)) (ratio (Δ r)) (λ l → ratio-inverse (Δ r) (h r l))))
  where
  Δ : Fin _ → ℕ
  Δ r = (lookup R r ∸ e) ℕ.+ (toℕ k ∸ toℕ r)
  f g : Fin _ → ℚ
  f r = value (r <? k) (ratio⁻¹ (Δ r))
  g r = value (r <? k) (ratio (Δ r))

product-rec⁻¹ : ∀ {ν : Partition a} → SYT n ν → ℚ
product-rec⁻¹ (nil _) = 1ℚ
product-rec⁻¹ {ν = ν} (grow {k = k} c t) = product-rec⁻¹ t * step⁻¹ (dec (rows ν) k) k (end (rows ν) k)

-- The rows above a corner exceed its column: Δ ≥ 2.
corner-gap : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) r → r Fin.< k → 2 ℕ.≤ (lookup (dec (rows ν) k) r ∸ end (rows ν) k) ℕ.+ (toℕ k ∸ toℕ r)
corner-gap {ν = ν} {k} c r lt = NP.+-mono-≤ (NP.m<n⇒0<n∸m longer) (NP.m<n⇒0<n∸m lt)
  where
  longer : end (rows ν) k < lookup (dec (rows ν) k) r
  longer = subst (end (rows ν) k <_) (sym (dec-other (rows ν) (λ h → NP.<-irrefl (cong toℕ h) lt)))
    (NP.≤-trans (NP.≤-reflexive (sym (dec-same c))) (decreasing-lookup (decr ν) lt))

product-rec⁻¹-product-rec : ∀ {ν : Partition a} (t : SYT n ν) → product-rec⁻¹ t * product-rec t ≡ 1ℚ
product-rec⁻¹-product-rec (nil _) = Q.*-identityˡ 1ℚ
product-rec⁻¹-product-rec {ν = ν} (grow {k = k} c t) =
  trans (regroup (product-rec⁻¹ t) S⁻¹ (product-rec t) S)
    (trans (cong₂ _*_ (product-rec⁻¹-product-rec t) (step-inverse {R = dec (rows ν) k} {k = k} (end (rows ν) k) (corner-gap {ν = ν} c))) (Q.*-identityˡ 1ℚ))
  where
  S = step (dec (rows ν) k) k (end (rows ν) k)
  S⁻¹ = step⁻¹ (dec (rows ν) k) k (end (rows ν) k)
  regroup : ∀ p p′ q q′ → (p * p′) * (q * q′) ≡ (p * q) * (p′ * q′)
  regroup = solve-∀
