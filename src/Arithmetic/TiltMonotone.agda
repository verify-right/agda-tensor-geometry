{-# OPTIONS --safe --without-K #-}
-- Monotonicity of the tilted mean μ = A/Z in the tilt a/b (Lemma 15, step (a)),
-- in cleared form
--   a ≤ a'  ⟹  A(a)·Z(a') ≤ A(a')·Z(a).
-- Termwise, pᵢ = uᵢ/(uᵢ+vᵢ) increases with uᵢ.  The induction on the number of
-- modes uses the identity
--   (d u Z + (u+v) A)·(u'+v) Z' + R = (d u' Z' + (u'+v) A')·(u+v) Z,
--   R = d Z Z' v (u'−u) + (u+v)(u'+v)(A' Z − A Z').
module Arithmetic.TiltMonotone where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.TiltModes

-- One mode: if u ≤ u' and the previous modes are ordered, so are the extended ones.
mono-step : ∀ {d u u' v Z Z' A A'} →
  0ℤ ≤ d → 0ℤ ≤ u → 0ℤ ≤ v → 0ℤ ≤ Z → 0ℤ ≤ Z' → u ≤ u' → A * Z' ≤ A' * Z →
  (d * u * Z + (u + v) * A) * ((u' + v) * Z') ≤ (d * u' * Z' + (u' + v) * A') * ((u + v) * Z)
mono-step {d} {u} {u'} {v} {Z} {Z'} {A} {A'} pd pu pv pZ pZ' uu' IH =
  drop-rem {y = R} (e d u u' v Z Z' A A') nn
  where
  R = d * Z * Z' * v * (u' - u) + (u + v) * (u' + v) * (A' * Z - A * Z')
  pu' : 0ℤ ≤ u'
  pu' = ℤ.≤-trans pu uu'
  nn : 0ℤ ≤ R
  nn = 0≤+ (0≤* (0≤* (0≤* (0≤* pd pZ) pZ') pv) (ℤ.i≤j⇒0≤j-i uu'))
           (0≤* (0≤* (0≤+ pu pv) (0≤+ pu' pv)) (ℤ.i≤j⇒0≤j-i IH))
  e : ∀ d u u' v Z Z' A A' →
      (d * u * Z + (u + v) * A) * ((u' + v) * Z')
      + (d * Z * Z' * v * (u' - u) + (u + v) * (u' + v) * (A' * Z - A * Z'))
      ≡ (d * u' * Z' + (u' + v) * A') * ((u + v) * Z)
  e = solve-∀

mono : ∀ {a a' b} → 0ℤ ≤ a → a ≤ a' → + 1 ≤ b → ∀ N →
  AA a b N * ZZ a' b N ≤ AA a' b N * ZZ a b N
mono pa aa' pb zero    = ℤ.≤-refl
mono {a} {a'} {b} pa aa' pb (suc N) =
  mono-step (dd≥0 N) (0≤mode pa N) (0≤1 (1≤mode pb N)) (0≤1 (1≤ZZ pa pb N))
            (0≤1 (1≤ZZ pa' pb N))
            (*-mono-nn pa (0≤pw (0≤* pa pa) N) aa'
               (pw-mono (0≤* pa pa) (*-mono-nn pa pa aa' aa') N))
            (mono pa aa' pb N)
  where pa' = ℤ.≤-trans pa aa'
