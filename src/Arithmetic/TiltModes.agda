{-# OPTIONS --safe --without-K #-}
-- The mode vectors of the tilted product measure in Lemma 15 of the fermionic
-- state count, and elementary nonnegativity and monotonicity facts.
--
-- Mode i < N has weight dᵢ = 2i+1 and occupation weight uᵢ = x·(x²)^i = x^dᵢ,
-- empty weight vᵢ = y·(y²)^i = y^dᵢ, where x = a and y = b are integers
-- (the tilt is a/b).  Modes are listed from the largest index down, so that
-- adding a mode is a cons and the recursions of ProductMoments (Z, A, Vc)
-- unfold by `refl`:
--   ZZ a b (N+1) = (u_N + v_N) · ZZ a b N.
module Arithmetic.TiltModes where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; _≤_; _<_; +_; +≤+; +<+; nonNegative; positive)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Arithmetic.GeometricSizing public using (pw; dd; 0≤+; 0≤*; 0≤pw; drop-rem)
open import Probability.ProductMoments using (Z; A; Vc)

------------------------------------------------------------------------
-- Vectors and the cleared quantities

dsv : (N : ℕ) → Vec ℤ N
dsv zero    = []
dsv (suc N) = dd N ∷ dsv N

-- x·(x²)^i for i = N−1, …, 0
mv : ℤ → (N : ℕ) → Vec ℤ N
mv x zero    = []
mv x (suc N) = x * pw (x * x) N ∷ mv x N

ZZ AA VV : ℤ → ℤ → ℕ → ℤ
ZZ a b N = Z (mv a N) (mv b N)
AA a b N = A (dsv N) (mv a N) (mv b N)
VV a b N = Vc (dsv N) (mv a N) (mv b N)

------------------------------------------------------------------------
-- Order helpers

1≤* : ∀ {x y} → + 1 ≤ x → + 1 ≤ y → + 1 ≤ x * y
1≤* {x} {y} px py =
  ℤ.≤-trans py (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.*-identityˡ y)))
    (ℤ.*-monoʳ-≤-nonNeg y {{nonNegative (ℤ.≤-trans (+≤+ z≤n) py)}} px))

0≤1 : ∀ {x} → + 1 ≤ x → 0ℤ ≤ x
0≤1 p = ℤ.≤-trans (+≤+ z≤n) p

-- product of two monotone nonnegative factors
*-mono-nn : ∀ {x y u w} → 0ℤ ≤ x → 0ℤ ≤ u → x ≤ y → u ≤ w → x * u ≤ y * w
*-mono-nn {x} {y} {u} {w} px pu xy uw =
  ℤ.≤-trans (ℤ.*-monoʳ-≤-nonNeg u {{nonNegative pu}} xy)
            (ℤ.*-monoˡ-≤-nonNeg y {{nonNegative (ℤ.≤-trans px xy)}} uw)

1≤pw : ∀ {x} → + 1 ≤ x → ∀ n → + 1 ≤ pw x n
1≤pw px zero    = +≤+ (Data.Nat.Base.s≤s z≤n)
1≤pw px (suc n) = 1≤* px (1≤pw px n)

pw-mono : ∀ {x y} → 0ℤ ≤ x → x ≤ y → ∀ n → pw x n ≤ pw y n
pw-mono px xy zero    = ℤ.≤-refl
pw-mono px xy (suc n) = *-mono-nn px (0≤pw px n) xy (pw-mono px xy n)

dd≥0 : ∀ N → 0ℤ ≤ dd N
dd≥0 zero    = +≤+ z≤n
dd≥0 (suc N) = 0≤+ (dd≥0 N) (+≤+ z≤n)

-- the mode weight x·(x²)^N
0≤mode : ∀ {x} → 0ℤ ≤ x → ∀ N → 0ℤ ≤ x * pw (x * x) N
0≤mode px N = 0≤* px (0≤pw (0≤* px px) N)

1≤mode : ∀ {x} → + 1 ≤ x → ∀ N → + 1 ≤ x * pw (x * x) N
1≤mode px N = 1≤* px (1≤pw (1≤* px px) N)

------------------------------------------------------------------------
-- Z ≥ 1 and A ≥ 0

1≤+ : ∀ {x y} → 0ℤ ≤ x → + 1 ≤ y → + 1 ≤ x + y
1≤+ {x} {y} px py =
  ℤ.≤-trans py (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityˡ y))) (ℤ.+-monoˡ-≤ y px))

1≤ZZ : ∀ {a b} → 0ℤ ≤ a → + 1 ≤ b → ∀ N → + 1 ≤ ZZ a b N
1≤ZZ pa pb zero    = ℤ.≤-refl
1≤ZZ {a} {b} pa pb (suc N) =
  1≤* (1≤+ (0≤mode pa N) (1≤mode pb N)) (1≤ZZ pa pb N)

0≤AA : ∀ {a b} → 0ℤ ≤ a → + 1 ≤ b → ∀ N → 0ℤ ≤ AA a b N
0≤AA pa pb zero    = ℤ.≤-refl
0≤AA {a} {b} pa pb (suc N) =
  0≤+ (0≤* (0≤* (dd≥0 N) (0≤mode pa N)) (0≤1 (1≤ZZ pa pb N)))
      (0≤* (0≤+ (0≤mode pa N) (0≤1 (1≤mode pb N))) (0≤AA pa pb N))

------------------------------------------------------------------------
-- Multiplying and cancelling

mulˡ : ∀ {c x y} → 0ℤ ≤ c → x ≤ y → c * x ≤ c * y
mulˡ {c} pc xy = ℤ.*-monoˡ-≤-nonNeg c {{nonNegative pc}} xy

mulʳ : ∀ {c x y} → 0ℤ ≤ c → x ≤ y → x * c ≤ y * c
mulʳ {c} pc xy = ℤ.*-monoʳ-≤-nonNeg c {{nonNegative pc}} xy

pos : ∀ {k} → + 1 ≤ k → 0ℤ < k
pos (+≤+ p) = +<+ p

cancelʳ : ∀ {k} i j → + 1 ≤ k → i * k ≤ j * k → i ≤ j
cancelʳ {k} i j pk = ℤ.*-cancelʳ-≤-pos i j k {{positive (pos pk)}}
