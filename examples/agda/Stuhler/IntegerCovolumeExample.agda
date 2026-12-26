{-# OPTIONS --safe --without-K #-}
-- `Stuhler.IntegerCovolume.supermodular` for two planes in ℤ³ that meet in a line.
--   w = (1,1,0) spans the intersection of L₁ = ⟨w, u⟩ and L₂ = ⟨w, v⟩, with u = (0,1,1), v = (1,0,1).
--   If y ∈ L₁ then y₁ = y₀ + y₂; if y ∈ L₂ then y₀ = y₁ + y₂. Together 2·y₂ = 0, so y = y₀·w.
--   L₁ + L₂ has index 2 in its saturation ℤ³, so the inequality reads 1 · 2 ≤ 3 · 3; the values 1 and 2 of
--   the saturation are not computed here, because normalising the Smith basis is expensive.
-- Unlike `Stuhler.CovolumeTransferExample`, the change of basis and its determinant come from the general
-- theorem, and no function extensionality is assumed.
module Stuhler.IntegerCovolumeExample where

open import Data.Nat.Base using (_≤_; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _,_; map₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing) using (hcat)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (Independent; InSpan; MeetsIn; left-inverse-independent)
open import Arithmetic.SumIndependence using (SaturationBasis)
open import Stuhler.IntegerCovolume using (covol²; supermodular)

vec : ℤ → ℤ → ℤ → Matrix 3 1
vec a b c zero _ = a
vec a b c (suc zero) _ = b
vec a b c (suc (suc zero)) _ = c

w u v : Matrix 3 1
w = vec (+ 1) (+ 1) (+ 0)
u = vec (+ 0) (+ 1) (+ 1)
v = vec (+ 1) (+ 0) (+ 1)

-- Left inverses: coordinates (0,2) of [w | u] and (1,2) of [w | v].
rows : Fin 3 → Fin 3 → Matrix 2 3
rows i j zero = I i
rows i j (suc zero) = I j

independent-wu : Independent (hcat w u)
independent-wu = left-inverse-independent {A = hcat w u} (rows zero (suc (suc zero)))
  λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl }

independent-wv : Independent (hcat w v)
independent-wv = left-inverse-independent {A = hcat w v} (rows (suc zero) (suc (suc zero)))
  λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl }

private
  plane-u : ∀ y → InSpan (hcat w u) y → y (suc zero) zero ≡ y zero zero ℤ.+ y (suc (suc zero)) zero
  plane-u y (X , e) = trans (sym (e (suc zero) zero))
    (trans (ring (X zero zero) (X (suc zero) zero)) (cong₂ ℤ._+_ (e zero zero) (e (suc (suc zero)) zero)))
    where
    ring : ∀ a b → + 1 ℤ.* a ℤ.+ (+ 1 ℤ.* b ℤ.+ + 0) ≡
      (+ 1 ℤ.* a ℤ.+ (+ 0 ℤ.* b ℤ.+ + 0)) ℤ.+ (+ 0 ℤ.* a ℤ.+ (+ 1 ℤ.* b ℤ.+ + 0))
    ring = solve-∀

  plane-v : ∀ y → InSpan (hcat w v) y → y zero zero ≡ y (suc zero) zero ℤ.+ y (suc (suc zero)) zero
  plane-v y (X , e) = trans (sym (e zero zero))
    (trans (ring (X zero zero) (X (suc zero) zero)) (cong₂ ℤ._+_ (e (suc zero) zero) (e (suc (suc zero)) zero)))
    where
    ring : ∀ a b → + 1 ℤ.* a ℤ.+ (+ 1 ℤ.* b ℤ.+ + 0) ≡
      (+ 1 ℤ.* a ℤ.+ (+ 0 ℤ.* b ℤ.+ + 0)) ℤ.+ (+ 0 ℤ.* a ℤ.+ (+ 1 ℤ.* b ℤ.+ + 0))
    ring = solve-∀

  -- b = a + c and a = b + c give c = 0.
  height-zero : ∀ a b c → b ≡ a ℤ.+ c → a ≡ b ℤ.+ c → c ≡ + 0
  height-zero a b c p q = ZP.*-cancelʳ-≡ c (+ 0) (+ 2)
    (trans (double a b c) (trans (cong₂ (λ x y → (x ℤ.- a) ℤ.+ (y ℤ.- b)) (sym p) (sym q)) (cancel a b)))
    where
    double : ∀ a b c → c ℤ.* + 2 ≡ ((a ℤ.+ c) ℤ.- a) ℤ.+ ((b ℤ.+ c) ℤ.- b)
    double = solve-∀
    cancel : ∀ a b → (b ℤ.- a) ℤ.+ (a ℤ.- b) ≡ + 0
    cancel = solve-∀

meet : MeetsIn (hcat w u) (hcat w v) w
meet y inU inV = (λ _ _ → y zero zero) , line
  where
  a = y zero zero
  b = y (suc zero) zero
  c = y (suc (suc zero)) zero
  c≡0 : c ≡ + 0
  c≡0 = height-zero a b c (plane-u y inU) (plane-v y inV)
  one : ∀ a → + 1 ℤ.* a ℤ.+ + 0 ≡ a
  one = solve-∀
  line : w · (λ _ _ → a) ≋ y
  line zero zero = one a
  line (suc zero) zero = trans (one a) (sym (trans (plane-u y inU) (trans (cong (λ t → a ℤ.+ t) c≡0) (ZP.+-identityʳ a))))
  line (suc (suc zero)) zero = sym c≡0

-- covol² of the intersection and of the two planes.
line-value : covol² w ≡ 2
line-value = refl

plane-values : covol² (hcat w u) * covol² (hcat w v) ≡ 9
plane-values = refl

private
  -- Stated for an arbitrary number d, so that the covolume of the saturation is not normalised.
  numbers : ∀ {d a b} → d * a ≤ b → a ≡ 2 → b ≡ 9 → d * 2 ≤ 9
  numbers h refl refl = h

-- covol²(sat(L₁ + L₂)) · 2 ≤ 9.
result : ∃ λ (S : SaturationBasis (hcat (hcat w u) v)) → covol² (SaturationBasis.J S) * 2 ≤ 9
result = map₂ (λ {S} h → numbers {covol² (SaturationBasis.J S)} {covol² w} {covol² (hcat w u) * covol² (hcat w v)} h
    line-value plane-values)
  (supermodular w u v independent-wu independent-wv meet)
