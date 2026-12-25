{-# OPTIONS --safe --without-K #-}
-- Step bound for the tilted mean (Lemma 15 (c)): for adjacent grid points
-- a and a' = a+1 with D = A(a')·Z(a) − A(a)·Z(a'),
--   s'³·D ≤ b·(b⁴+6a'²b²+a'⁴)·Z(a)·Z(a'),   s' = b² − a'².
-- Termwise p'−p = b^d(u'−u)/((u+v)(u'+v)) ≤ d(u'−u)/v, and
-- a'·(a'^d − a^d) ≤ d·a'^d  (mode-diff), so  a'·W ≤ T₂(a')  where
-- W is the geometric-type sum of d(u'−u); then bound₂ applies.
module Arithmetic.TiltStep where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.TiltModes
open import Arithmetic.TiltMonotone using (mono)
open import Arithmetic.GeometricSizing using (T₂; bound₂; n2)
open import Arithmetic.TiltEndpoints using (upperV)

-- a'·(a'^d − a^d) ≤ d·a'^d for a' = a+1 and the modes a·(a²)^N
mode-diff : ∀ {a} → 0ℤ ≤ a → ∀ N →
  (a + + 1) * ((a + + 1) * pw ((a + + 1) * (a + + 1)) N - a * pw (a * a) N)
  ≤ dd N * ((a + + 1) * pw ((a + + 1) * (a + + 1)) N)
mode-diff {a} pa zero    = drop-rem {y = 0ℤ} (e a) ℤ.≤-refl
  where
  e : ∀ a → (a + + 1) * ((a + + 1) * + 1 - a * + 1) + 0ℤ ≡ + 1 * ((a + + 1) * + 1)
  e = solve-∀
mode-diff {a} pa (suc N) =
  drop-rem {y = X * X * s1 + X * (X * p + t * (+ 2 * a + + 1))} (e a p q (dd N)) nn
  where
  X = a + + 1
  p = pw (X * X) N
  q = pw (a * a) N
  s1 = dd N * (X * p) - X * (X * p - a * q)
  t = X * p - a * q
  a≤X : a ≤ X
  a≤X = drop-rem {y = + 1} refl (+≤+ z≤n)
  pX : 0ℤ ≤ X
  pX = ℤ.≤-trans pa a≤X
  pp : 0ℤ ≤ p
  pp = 0≤pw (0≤* pX pX) N
  tt : 0ℤ ≤ t
  tt = ℤ.i≤j⇒0≤j-i (*-mono-nn pa (0≤pw (0≤* pa pa) N) a≤X
                      (pw-mono (0≤* pa pa) (*-mono-nn pa pa a≤X a≤X) N))
  nn : 0ℤ ≤ X * X * s1 + X * (X * p + t * (+ 2 * a + + 1))
  nn = 0≤+ (0≤* (0≤* pX pX) (ℤ.i≤j⇒0≤j-i (mode-diff pa N)))
           (0≤* pX (0≤+ (0≤* pX pp) (0≤* tt (0≤+ (0≤* n2 pa) (+≤+ z≤n)))))
  e : ∀ a p q d →
      (a + + 1) * ((a + + 1) * ((a + + 1) * (a + + 1) * p) - a * (a * a * q))
      + ((a + + 1) * (a + + 1) * (d * ((a + + 1) * p) - (a + + 1) * ((a + + 1) * p - a * q))
         + (a + + 1) * ((a + + 1) * p + ((a + + 1) * p - a * q) * (+ 2 * a + + 1)))
      ≡ (d + + 2) * ((a + + 1) * ((a + + 1) * (a + + 1) * p))
  e = solve-∀

mode-le : ∀ {a} → 0ℤ ≤ a → ∀ N → a * pw (a * a) N ≤ (a + + 1) * pw ((a + + 1) * (a + + 1)) N
mode-le {a} pa N =
  *-mono-nn pa (0≤pw (0≤* pa pa) N) a≤X (pw-mono (0≤* pa pa) (*-mono-nn pa pa a≤X a≤X) N)
  where
  a≤X : a ≤ a + + 1
  a≤X = drop-rem {y = + 1} refl (+≤+ z≤n)

-- W r a N = Σ_{i<N} d_i (u'_i − u_i)·r^{N−1−i},  u' the modes at a+1
W : ℤ → ℤ → ℕ → ℤ
W r a zero    = 0ℤ
W r a (suc N) = r * W r a N + dd N * ((a + + 1) * pw ((a + + 1) * (a + + 1)) N - a * pw (a * a) N)

DD : ℤ → ℤ → ℕ → ℤ
DD a b N = AA (a + + 1) b N * ZZ a b N - AA a b N * ZZ (a + + 1) b N

core₃ : ∀ {d u u' P b Wt Z Z' A A'} → 0ℤ ≤ d → 0ℤ ≤ u → u ≤ u' → 0ℤ ≤ P → 0ℤ ≤ b →
  0ℤ ≤ Z → 0ℤ ≤ Z' → (A' * Z - A * Z') * P ≤ b * Wt * (Z * Z') →
  ((d * u' * Z' + (u' + b * P) * A') * ((u + b * P) * Z)
   - (d * u * Z + (u + b * P) * A) * ((u' + b * P) * Z')) * ((b * b) * P)
  ≤ b * ((b * b) * Wt + d * (u' - u)) * (((u + b * P) * Z) * ((u' + b * P) * Z'))
core₃ {d} {u} {u'} {P} {b} {Wt} {Z} {Z'} {A} {A'} pd pu uu' pP pb pZ pZ' IH =
  drop-rem {y = R} (e d u u' P b Wt Z Z' A A') nn
  where
  pu' = ℤ.≤-trans pu uu'
  pv = 0≤* pb pP
  R = (u + b * P) * (u' + b * P) * (b * b) * (b * Wt * (Z * Z') - (A' * Z - A * Z') * P)
      + b * d * (u' - u) * (Z * Z') * (u * u' + u * (b * P) + (b * P) * u')
  nn : 0ℤ ≤ R
  nn = 0≤+ (0≤* (0≤* (0≤* (0≤+ pu pv) (0≤+ pu' pv)) (0≤* pb pb)) (ℤ.i≤j⇒0≤j-i IH))
           (0≤* (0≤* (0≤* (0≤* pb pd) (ℤ.i≤j⇒0≤j-i uu')) (0≤* pZ pZ'))
                (0≤+ (0≤+ (0≤* pu pu') (0≤* pu pv)) (0≤* pv pu')))
  e : ∀ d u u' P b Wt Z Z' A A' →
      ((d * u' * Z' + (u' + b * P) * A') * ((u + b * P) * Z)
       - (d * u * Z + (u + b * P) * A) * ((u' + b * P) * Z')) * ((b * b) * P)
      + ((u + b * P) * (u' + b * P) * (b * b) * (b * Wt * (Z * Z') - (A' * Z - A * Z') * P)
         + b * d * (u' - u) * (Z * Z') * (u * u' + u * (b * P) + (b * P) * u'))
      ≡ b * ((b * b) * Wt + d * (u' - u)) * (((u + b * P) * Z) * ((u' + b * P) * Z'))
  e = solve-∀

boundD : ∀ {a b} → 0ℤ ≤ a → + 1 ≤ b → ∀ N →
  DD a b N * pw (b * b) N ≤ b * W (b * b) a N * (ZZ a b N * ZZ (a + + 1) b N)
boundD pa pb zero    = 0≤* (0≤* (0≤1 pb) ℤ.≤-refl) (+≤+ z≤n)
boundD {a} {b} pa pb (suc N) =
  core₃ (dd≥0 N) (0≤mode pa N) (mode-le pa N) (0≤pw (0≤* (0≤1 pb) (0≤1 pb)) N) (0≤1 pb)
        (0≤1 (1≤ZZ pa pb N)) (0≤1 (1≤ZZ pa′ pb N)) (boundD pa pb N)
  where
  pa′ : 0ℤ ≤ a + + 1
  pa′ = ℤ.≤-trans pa (drop-rem {y = + 1} refl (+≤+ z≤n))

-- a'·W ≤ T₂(a')
W≤T : ∀ {a s} → 0ℤ ≤ a → 0ℤ ≤ s → ∀ N →
  (a + + 1) * W ((a + + 1) * (a + + 1) + s) a N ≤ T₂ (a + + 1) s N
W≤T {a} pa ps zero    = ℤ.≤-reflexive (ℤ.*-zeroʳ (a + + 1))
W≤T {a} {s} pa ps (suc N) =
  ℤ.≤-trans (ℤ.≤-reflexive (e (a + + 1) ((a + + 1) * (a + + 1) + s) (W ((a + + 1) * (a + + 1) + s) a N)
                              (dd N) (X * pw (X * X) N) (a * pw (a * a) N)))
    (ℤ.≤-trans (ℤ.+-mono-≤ (mulˡ pr (W≤T pa ps N)) (mulˡ (dd≥0 N) (mode-diff pa N)))
               (ℤ.≤-reflexive (e′ ((a + + 1) * (a + + 1) + s) (T₂ (a + + 1) s N) (dd N) (X * pw (X * X) N))))
  where
  X = a + + 1
  pX = ℤ.≤-trans pa (drop-rem {y = + 1} refl (+≤+ z≤n))
  pr : 0ℤ ≤ (a + + 1) * (a + + 1) + s
  pr = 0≤+ (0≤* pX pX) ps
  e : ∀ x r Wv d u' u → x * (r * Wv + d * (u' - u)) ≡ r * (x * Wv) + d * (x * (u' - u))
  e = solve-∀
  e′ : ∀ r T d u' → r * T + d * (d * u') ≡ r * T + d * d * u'
  e′ = solve-∀

------------------------------------------------------------------------
-- Closed form for the step

stepD : ∀ {a s b} → 0ℤ ≤ a → 0ℤ ≤ s → + 1 ≤ b → (a + + 1) * (a + + 1) + s ≡ b * b → ∀ N →
  s * s * s * DD a b N
  ≤ b * ((b * b) * (b * b) + + 6 * ((a + + 1) * (a + + 1)) * (b * b) + (a + + 1) * (a + + 1) * ((a + + 1) * (a + + 1)))
      * (ZZ a b N * ZZ (a + + 1) b N)
stepD {a} {s} {b} pa ps pb eq N =
  cancelʳ _ _ (1≤* pX1 (1≤pw (1≤* pb pb) N)) (
    begin
      s * s * s * DD a b N * (X * P)
        ≡⟨ re1 (s * s * s) (DD a b N) X P ⟩
      s * s * s * X * (DD a b N * P)
        ≤⟨ mulˡ (0≤* s3 pX) (boundD pa pb N) ⟩
      s * s * s * X * (b * W (b * b) a N * (ZZ a b N * ZZ X b N))
        ≡⟨ re2 (s * s * s) X b (W (b * b) a N) (ZZ a b N * ZZ X b N) ⟩
      b * (ZZ a b N * ZZ X b N) * (s * s * s * (X * W (b * b) a N))
        ≤⟨ mulˡ (0≤* (0≤1 pb) zz) (mulˡ s3 aW) ⟩
      b * (ZZ a b N * ZZ X b N) * (s * s * s * T₂ X s N)
        ≤⟨ mulˡ (0≤* (0≤1 pb) zz) bd ⟩
      b * (ZZ a b N * ZZ X b N) * (X * R * P)
        ≡⟨ re3 b (ZZ a b N * ZZ X b N) X R P ⟩
      b * R * (ZZ a b N * ZZ X b N) * (X * P) ∎)
  where
  open ℤ.≤-Reasoning
  X = a + + 1
  P = pw (b * b) N
  R = (b * b) * (b * b) + + 6 * (X * X) * (b * b) + X * X * (X * X)
  pX : 0ℤ ≤ X
  pX = ℤ.≤-trans pa (drop-rem {y = + 1} refl (+≤+ z≤n))
  pX1 : + 1 ≤ X
  pX1 = ℤ.≤-trans (+≤+ (Data.Nat.Base.s≤s z≤n))
          (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityˡ _))) (ℤ.+-monoˡ-≤ (+ 1) pa))
  s3 : 0ℤ ≤ s * s * s
  s3 = 0≤* (0≤* ps ps) ps
  zz : 0ℤ ≤ ZZ a b N * ZZ X b N
  zz = 0≤* (0≤1 (1≤ZZ pa pb N)) (0≤1 (1≤ZZ pX pb N))
  aW : X * W (b * b) a N ≤ T₂ X s N
  aW = subst (λ r → X * W r a N ≤ T₂ X s N) eq (W≤T pa ps N)
  bd : s * s * s * T₂ X s N ≤ X * R * P
  bd = subst (λ r → s * s * s * T₂ X s N ≤ X * (r * r + + 6 * (X * X) * r + X * X * (X * X)) * pw r N)
             eq (bound₂ pX ps N)
  re1 : ∀ x D X P → x * D * (X * P) ≡ x * X * (D * P)
  re1 = solve-∀
  re2 : ∀ x X b Wv zz → x * X * (b * Wv * zz) ≡ b * zz * (x * (X * Wv))
  re2 = solve-∀
  re3 : ∀ b zz X R P → b * zz * (X * R * P) ≡ b * R * zz * (X * P)
  re3 = solve-∀

------------------------------------------------------------------------
-- The grid step and the variance below the point x + q ≤ b (x = a/b ≤ 1 − q/b)

cube-mono : ∀ {x y} → 0ℤ ≤ x → x ≤ y → x * x * x ≤ y * y * y
cube-mono px xy = *-mono-nn (0≤* px px) px (*-mono-nn px px xy xy) xy

-- (b²)² + 6x²b² + x⁴ ≤ 8 b⁴ for 0 ≤ x ≤ b
R≤ : ∀ {x b} → 0ℤ ≤ x → x ≤ b → (b * b) * (b * b) + + 6 * (x * x) * (b * b) + x * x * (x * x)
     ≤ + 8 * (b * b * (b * b))
R≤ {x} {b} px xb = ℤ.≤-trans step (ℤ.≤-reflexive (e b))
  where
  n6 : 0ℤ ≤ + 6
  n6 = +≤+ z≤n
  pbb : 0ℤ ≤ b * b
  pbb = 0≤* (ℤ.≤-trans px xb) (ℤ.≤-trans px xb)
  xx≤bb : x * x ≤ b * b
  xx≤bb = *-mono-nn px px xb xb
  m6 : + 6 * (x * x) * (b * b) ≤ + 6 * (b * b) * (b * b)
  m6 = *-mono-nn (0≤* n6 (0≤* px px)) pbb (*-mono-nn n6 (0≤* px px) ℤ.≤-refl xx≤bb) ℤ.≤-refl
  m4 : x * x * (x * x) ≤ b * b * (b * b)
  m4 = *-mono-nn (0≤* px px) (0≤* px px) xx≤bb xx≤bb
  e : ∀ b → b * b * (b * b) + + 6 * (b * b) * (b * b) + b * b * (b * b) ≡ + 8 * (b * b * (b * b))
  e = solve-∀
  step : (b * b) * (b * b) + + 6 * (x * x) * (b * b) + x * x * (x * x)
         ≤ b * b * (b * b) + + 6 * (b * b) * (b * b) + b * b * (b * b)
  step = ℤ.+-mono-≤ (ℤ.+-mono-≤ (ℤ.≤-refl {b * b * (b * b)}) m6) m4

-- q·b ≤ b² − x² when x + q ≤ b
sLower : ∀ {q x b} → 0ℤ ≤ q → 0ℤ ≤ x → x + q ≤ b → q * b ≤ b * b - x * x
sLower {q} {x} {b} pq px xq =
  ℤ.≤-trans (ℤ.≤-reflexive (refl′ b)) (ℤ.≤-trans (*-mono-nn pq pb qb bb) (ℤ.≤-reflexive (e b x)))
  where
  refl′ : ∀ b → q * b ≡ q * b
  refl′ b = refl
  pb : 0ℤ ≤ b
  pb = ℤ.≤-trans (0≤+ px pq) xq
  qb : q ≤ b - x
  qb = drop-rem {y = b - (x + q)} (e2 q x b) (ℤ.i≤j⇒0≤j-i xq)
    where
    e2 : ∀ q x b → q + (b - (x + q)) ≡ b - x
    e2 = solve-∀
  bb : b ≤ b + x
  bb = drop-rem {y = x} refl px
  e : ∀ b x → (b - x) * (b + x) ≡ b * b - x * x
  e = solve-∀
