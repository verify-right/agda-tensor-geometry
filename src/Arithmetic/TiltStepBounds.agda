{-# OPTIONS --safe --without-K #-}

-- Step and variance bounds in the form used by the tilt selection.
-- For x + q ≤ b (x = a/b ≤ 1 − q/b) with s = b² − x²:
--   q³·(A(a+1)Z(a) − A(a)Z(a+1)) ≤ 8 b² Z(a) Z(a+1)
--   q³·V(a)                      ≤ 8 b³ Z(a)²

module Arithmetic.TiltStepBounds where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.TiltModes
open import Arithmetic.TiltMonotone using (mono)
open import Arithmetic.TiltEndpoints using (upperV)
open import Arithmetic.TiltStep

-- generic: q·b ≤ s, s³Y ≤ b·C·G  ⟹  q³Y·b³ ≤ b·C·G
qcube : ∀ {q s b Y C G} → 0ℤ ≤ q → 0ℤ ≤ Y → 0ℤ ≤ b → q * b ≤ s →
  s * s * s * Y ≤ b * C * G → (q * q * q * Y) * (b * b * b) ≤ b * C * G
qcube {q} {s} {b} {Y} pq pY pb qb H =
  ℤ.≤-trans (ℤ.≤-trans (ℤ.≤-reflexive (e q Y b))
                       (*-mono-nn (0≤* (0≤* (0≤* pq pb) (0≤* pq pb)) (0≤* pq pb)) pY
                          (cube-mono (0≤* pq pb) qb) ℤ.≤-refl))
            H
  where
  e : ∀ q Y b → (q * q * q * Y) * (b * b * b) ≡ (q * b) * (q * b) * (q * b) * Y
  e = solve-∀

bmono : ∀ {b C C' G} → 0ℤ ≤ b → 0ℤ ≤ C → 0ℤ ≤ G → C ≤ C' → b * C * G ≤ b * C' * G
bmono pb pC pG CC = *-mono-nn (0≤* pb pC) pG (*-mono-nn pb pC ℤ.≤-refl CC) ℤ.≤-refl

-- s = b² − x² is non-negative and ≥ q·b
sNonneg : ∀ {x b} → 0ℤ ≤ x → x ≤ b → 0ℤ ≤ b * b - x * x
sNonneg px xb = ℤ.i≤j⇒0≤j-i (*-mono-nn px px xb xb)

stepQ : ∀ {a q b} → 0ℤ ≤ a → 0ℤ ≤ q → + 1 ≤ b → (a + + 1) + q ≤ b → ∀ N →
  (q * q * q * DD a b N) ≤ + 8 * (b * b) * (ZZ a b N * ZZ (a + + 1) b N)
stepQ {a} {q} {b} pa pq pb xq N =
  cancelʳ _ _ (1≤* (1≤* pb pb) pb)
    (ℤ.≤-trans (qcube pq pD (0≤1 pb) (sLower pq pX xq) H)
      (ℤ.≤-trans (bmono (0≤1 pb) (0≤R) pG (R≤ pX Xb))
                 (ℤ.≤-reflexive (e b (ZZ a b N * ZZ X b N)))))
  where
  X = a + + 1
  pX : 0ℤ ≤ X
  pX = ℤ.≤-trans pa (drop-rem {y = + 1} refl (+≤+ z≤n))
  pb0 : 0ℤ ≤ b
  pb0 = 0≤1 pb
  Xb : X ≤ b
  Xb = ℤ.≤-trans (drop-rem {y = q} refl pq) xq
  n6 : 0ℤ ≤ + 6
  n6 = +≤+ z≤n
  pD : 0ℤ ≤ DD a b N
  pD = ℤ.i≤j⇒0≤j-i (mono pa (drop-rem {y = + 1} refl (+≤+ z≤n)) pb N)
  pG : 0ℤ ≤ ZZ a b N * ZZ X b N
  pG = 0≤* (0≤1 (1≤ZZ pa pb N)) (0≤1 (1≤ZZ pX pb N))
  0≤R : 0ℤ ≤ (b * b) * (b * b) + + 6 * (X * X) * (b * b) + X * X * (X * X)
  0≤R = 0≤+ (0≤+ (0≤* (0≤* pb0 pb0) (0≤* pb0 pb0)) (0≤* (0≤* n6 (0≤* pX pX)) (0≤* pb0 pb0)))
            (0≤* (0≤* pX pX) (0≤* pX pX))
  solve-eq : ∀ X b → X * X + (b * b - X * X) ≡ b * b
  solve-eq = solve-∀
  H : (b * b - X * X) * (b * b - X * X) * (b * b - X * X) * DD a b N
      ≤ b * ((b * b) * (b * b) + + 6 * (X * X) * (b * b) + X * X * (X * X)) * (ZZ a b N * ZZ X b N)
  H = stepD pa (sNonneg pX Xb) pb (solve-eq X b) N
  e : ∀ b G → b * (+ 8 * (b * b * (b * b))) * G ≡ (+ 8 * (b * b) * G) * (b * b * b)
  e = solve-∀

0≤VV : ∀ {a b} → 0ℤ ≤ a → + 1 ≤ b → ∀ N → 0ℤ ≤ VV a b N
0≤VV pa pb zero    = ℤ.≤-refl
0≤VV {a} {b} pa pb (suc N) =
  0≤+ (0≤* (0≤* (0≤* (0≤* (dd≥0 N) (dd≥0 N)) (0≤mode pa N)) (0≤mode (0≤1 pb) N))
           (0≤* (0≤1 (1≤ZZ pa pb N)) (0≤1 (1≤ZZ pa pb N))))
      (0≤* (0≤* (0≤+ (0≤mode pa N) (0≤mode (0≤1 pb) N)) (0≤+ (0≤mode pa N) (0≤mode (0≤1 pb) N)))
           (0≤VV pa pb N))

varQ : ∀ {a q b} → 0ℤ ≤ a → 0ℤ ≤ q → + 1 ≤ b → a + q ≤ b → ∀ N →
  q * q * q * VV a b N ≤ + 8 * (b * b * b) * (ZZ a b N * ZZ a b N)
varQ {a} {q} {b} pa pq pb xq N =
  cancelʳ _ _ (1≤* (1≤* pb pb) pb)
    (ℤ.≤-trans (qcube pq (0≤VV pa pb N) pb0 (sLower pq pa xq) H)
      (ℤ.≤-trans (bmono pb0 0≤C pG CC) (ℤ.≤-reflexive (e b (ZZ a b N * ZZ a b N)))))
  where
  pb0 : 0ℤ ≤ b
  pb0 = 0≤1 pb
  ab : a ≤ b
  ab = ℤ.≤-trans (drop-rem {y = q} refl pq) xq
  pG : 0ℤ ≤ ZZ a b N * ZZ a b N
  pG = 0≤* (0≤1 (1≤ZZ pa pb N)) (0≤1 (1≤ZZ pa pb N))
  n6 : 0ℤ ≤ + 6
  n6 = +≤+ z≤n
  0≤C : 0ℤ ≤ a * ((b * b) * (b * b) + + 6 * (a * a) * (b * b) + a * a * (a * a))
  0≤C = 0≤* pa (0≤+ (0≤+ (0≤* (0≤* pb0 pb0) (0≤* pb0 pb0)) (0≤* (0≤* n6 (0≤* pa pa)) (0≤* pb0 pb0)))
                    (0≤* (0≤* pa pa) (0≤* pa pa)))
  CC : a * ((b * b) * (b * b) + + 6 * (a * a) * (b * b) + a * a * (a * a)) ≤ b * (+ 8 * (b * b * (b * b)))
  CC = *-mono-nn pa (0≤+ (0≤+ (0≤* (0≤* pb0 pb0) (0≤* pb0 pb0)) (0≤* (0≤* n6 (0≤* pa pa)) (0≤* pb0 pb0)))
                         (0≤* (0≤* pa pa) (0≤* pa pa)))
                 ab (R≤ pa ab)
  eq : a * a + (b * b - a * a) ≡ b * b
  eq = solve-eq a b
    where solve-eq : ∀ X b → X * X + (b * b - X * X) ≡ b * b
          solve-eq = solve-∀
  H : (b * b - a * a) * (b * b - a * a) * (b * b - a * a) * VV a b N
      ≤ b * (a * ((b * b) * (b * b) + + 6 * (a * a) * (b * b) + a * a * (a * a))) * (ZZ a b N * ZZ a b N)
  H = upperV pa (sNonneg pa ab) pb eq N
  e : ∀ b G → b * (b * (+ 8 * (b * b * (b * b)))) * G ≡ (+ 8 * (b * b * b) * G) * (b * b * b)
  e = solve-∀
