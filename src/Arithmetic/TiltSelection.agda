{-# OPTIONS --safe --without-K #-}

-- Lemma 15 (tilt selection) in cleared integer form.
--
-- Parameters: j ≥ 128 (k = 4j), h = b = 256 j⁴ = k⁴, weights d_i = 2i+1,
-- modes u_i = a^{d_i}, v_i = b^{d_i}, N = K + 32 j² modes.
-- Target mean τ = h − 400 k³ = b − 25600 j³.
-- On the grid a ∈ {b − 64 j², …, b − j²} (x = a/b, 1 − x ∈ [1/(16k²), 4/k²])
-- there is a grid point a with
--     (τ − 524288 j²)·Z ≤ A ≤ τ·Z,       (524288 j² = 32768 k²)
--     V ≤ 2²⁷ j⁶ · Z²,                    (2²⁷ j⁶ = 32768 k⁶)
--     j² ≤ b − a ≤ 64 j².
-- The proof is a discrete intermediate value argument: the endpoint bounds
-- (TiltEndpoints, TiltHighEnd) give A ≤ τZ at b − 64j² and A > τZ at b − j²,
-- and the grid step bound (TiltStepBounds) controls the jump.

module Arithmetic.TiltSelection where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _<_)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; _<_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_; _×_; ∃)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.TiltModes
open import Arithmetic.TiltEndpoints using (lowEnd)
open import Arithmetic.TiltHighEnd using (highEnd)
open import Arithmetic.TiltStep using (DD)
open import Arithmetic.TiltStepBounds using (stepQ; varQ)
open import Arithmetic.GeometricSizing using (drop-rem; 0≤+; 0≤*)

------------------------------------------------------------------------
-- Discrete intermediate value theorem

ivt : (P : ℕ → Set) → (∀ m → Dec (P m)) → ∀ n → P 0 → ¬ P n →
      ∃ λ m → P m × ¬ P (suc m) × m ℕ.< n
ivt P dec zero    p0 np = ⊥-elim (np p0)
ivt P dec (suc n) p0 np with dec 1
... | no ¬p1 = 0 , p0 , ¬p1 , s≤s z≤n
... | yes p1 with ivt (λ m → P (suc m)) (λ m → dec (suc m)) n p1 np
...   | m , pm , npm , lt = suc m , pm , npm , s≤s lt

------------------------------------------------------------------------
-- Small helpers

nl : ∀ n → 0ℤ ≤ + n
nl n = +≤+ z≤n

nn-by : ∀ {x y} → x ≡ y → 0ℤ ≤ y → 0ℤ ≤ x
nn-by e p = subst (0ℤ ≤_) (sym e) p

le-by : ∀ {x y z} → x + z ≡ y → 0ℤ ≤ z → x ≤ y
le-by = drop-rem

cancelˡ : ∀ {k x y} → + 1 ≤ k → k * x ≤ k * y → x ≤ y
cancelˡ {k} {x} {y} pk h = cancelʳ x y pk
  (subst₂ _≤_ (ℤ.*-comm k x) (ℤ.*-comm k y) h)
  where open import Relation.Binary.PropositionalEquality using (subst₂)

no4 : + 4 ≤ 0ℤ → ⊥
no4 (+≤+ ())

------------------------------------------------------------------------
-- The grid point: consequences of  A(x) ≤ τZ(x),  A(x+1) > τZ(x+1)

Chosen : (x B Q C T : ℤ) (N : ℕ) → Set
Chosen x B Q C T N =
    ((T - + 524288 * Q) * ZZ x B N ≤ AA x B N)
  × (VV x B N ≤ + 134217728 * (Q * Q * Q) * (ZZ x B N * ZZ x B N))
  × (Q ≤ B - x)
  × (B - x ≤ C)

chosen : ∀ {x B Q C T N} → 0ℤ ≤ x → 0ℤ ≤ Q → + 1 ≤ B → + 1 ≤ Q * Q * Q →
  + 8 * (B * B) ≡ Q * Q * Q * (+ 524288 * Q) →
  + 8 * (B * B * B) ≡ Q * Q * Q * (+ 134217728 * (Q * Q * Q)) →
  (x + + 1) + Q ≤ B → B - C ≤ x →
  AA x B N ≤ T * ZZ x B N → ¬ (AA (x + + 1) B N ≤ T * ZZ (x + + 1) B N) →
  Chosen x B Q C T N
chosen {x} {B} {Q} {C} {T} {N} px pQ pB1 Q³≥1 hB2 hB3 XQ a0≤x pm npm =
  lower , var , qx , xc
  where
  X = x + + 1
  pX : 0ℤ ≤ X
  pX = ℤ.≤-trans px (drop-rem {y = + 1} refl (nl 1))
  xQ : x + Q ≤ B
  xQ = ℤ.≤-trans (ℤ.+-monoˡ-≤ Q (drop-rem {x = x} {y = + 1} refl (nl 1))) XQ
  pZ : + 1 ≤ ZZ x B N
  pZ = 1≤ZZ px pB1 N
  pZ' : + 1 ≤ ZZ X B N
  pZ' = 1≤ZZ pX pB1 N
  Q3 : 0ℤ ≤ Q * Q * Q
  Q3 = 0≤1 Q³≥1
  gt : T * ZZ X B N ≤ AA X B N
  gt = ℤ.<⇒≤ (ℤ.≰⇒> npm)
  Dge : (T * ZZ x B N - AA x B N) * ZZ X B N ≤ DD x B N
  Dge = le-by {z = (AA X B N - T * ZZ X B N) * ZZ x B N} (eD (AA X B N) (AA x B N) (ZZ X B N) (ZZ x B N) T)
          (0≤* (ℤ.i≤j⇒0≤j-i gt) (0≤1 pZ))
    where eD : ∀ A' A Z' Z T → (T * Z - A) * Z' + (A' - T * Z') * Z ≡ A' * Z - A * Z'
          eD = solve-∀
  st : Q * Q * Q * DD x B N ≤ + 8 * (B * B) * (ZZ x B N * ZZ X B N)
  st = stepQ px pQ pB1 XQ N
  c1 : (Q * Q * Q * (T * ZZ x B N - AA x B N)) * ZZ X B N ≤ (+ 8 * (B * B) * ZZ x B N) * ZZ X B N
  c1 = ℤ.≤-trans (ℤ.≤-trans (ℤ.≤-reflexive (ℤ.*-assoc (Q * Q * Q) _ _)) (mulˡ Q3 Dge))
         (ℤ.≤-trans st (ℤ.≤-reflexive (sym (ℤ.*-assoc (+ 8 * (B * B)) _ _))))
  c2 : Q * Q * Q * (T * ZZ x B N - AA x B N) ≤ + 8 * (B * B) * ZZ x B N
  c2 = cancelʳ _ _ pZ' c1
  c3 : Q * Q * Q * (T * ZZ x B N - AA x B N) ≤ Q * Q * Q * (+ 524288 * Q * ZZ x B N)
  c3 = ℤ.≤-trans c2 (ℤ.≤-reflexive (trans (cong (λ r → r * ZZ x B N) hB2) (ℤ.*-assoc (Q * Q * Q) (+ 524288 * Q) _)))
  c4 : T * ZZ x B N - AA x B N ≤ + 524288 * Q * ZZ x B N
  c4 = cancelˡ Q³≥1 c3
  lower : (T - + 524288 * Q) * ZZ x B N ≤ AA x B N
  lower = le-by {z = + 524288 * Q * ZZ x B N - (T * ZZ x B N - AA x B N)} (eL (+ 524288) T Q (ZZ x B N) (AA x B N))
            (ℤ.i≤j⇒0≤j-i c4)
    where eL : ∀ w T Q Z A → (T - w * Q) * Z + (w * Q * Z - (T * Z - A)) ≡ A
          eL = solve-∀
  v1 : Q * Q * Q * VV x B N ≤ + 8 * (B * B * B) * (ZZ x B N * ZZ x B N)
  v1 = varQ px pQ pB1 xQ N
  var : VV x B N ≤ + 134217728 * (Q * Q * Q) * (ZZ x B N * ZZ x B N)
  var = cancelˡ Q³≥1 (ℤ.≤-trans v1 (ℤ.≤-reflexive (trans (cong (λ r → r * (ZZ x B N * ZZ x B N)) hB3)
                       (ℤ.*-assoc (Q * Q * Q) (+ 134217728 * (Q * Q * Q)) _))))
  qx : Q ≤ B - x
  qx = le-by {z = B - (x + Q)} (eq1 Q x B) (ℤ.i≤j⇒0≤j-i xQ)
    where eq1 : ∀ q x b → q + (b - (x + q)) ≡ b - x
          eq1 = solve-∀
  xc : B - x ≤ C
  xc = le-by {z = x - (B - C)} (eq2 x B C) (ℤ.i≤j⇒0≤j-i a0≤x)
    where eq2 : ∀ x B C → (B - x) + (x - (B - C)) ≡ C
          eq2 = solve-∀

------------------------------------------------------------------------
-- The selection

module Select (j K : ℕ) (hj : 128 ℕ.≤ j) where

  J Q B C T a0 : ℤ
  J  = + j
  Q  = J * J
  B  = + 256 * (J * J * (J * J))
  C  = + 64 * (J * J)
  T  = B - + 25600 * (J * J * J)
  a0 = B - C

  M L N : ℕ
  M = 32 ℕ.* (j ℕ.* j)
  L = 63 ℕ.* (j ℕ.* j)
  N = K ℕ.+ M

  aa : ℕ → ℤ
  aa zero    = a0
  aa (suc m) = aa m + + 1

  P : ℕ → Set
  P m = AA (aa m) B N ≤ T * ZZ (aa m) B N

  pJ : + 128 ≤ J
  pJ = +≤+ hj
  p0J : 0ℤ ≤ J
  p0J = ℤ.≤-trans (nl 128) pJ
  p1J : + 1 ≤ J
  p1J = ℤ.≤-trans (+≤+ (s≤s z≤n)) pJ
  pE : 0ℤ ≤ J - + 128
  pE = ℤ.i≤j⇒0≤j-i pJ
  pQ : 0ℤ ≤ Q
  pQ = 0≤* p0J p0J
  p1J4 : + 1 ≤ J * J * (J * J)
  p1J4 = 1≤* (1≤* p1J p1J) (1≤* p1J p1J)
  pB1 : + 1 ≤ B
  pB1 = ℤ.≤-trans p1J4 (le-by {z = + 255 * (J * J * (J * J))} (e255 (J * J * (J * J)))
                          (0≤* (nl 255) (0≤1 p1J4)))
    where e255 : ∀ x → x + + 255 * x ≡ + 256 * x
          e255 = solve-∀
  pB0 : 0ℤ ≤ B
  pB0 = 0≤1 pB1
  p0C : 0ℤ ≤ C
  p0C = 0≤* (nl 64) pQ

  pa0 : 0ℤ ≤ a0
  pa0 = nn-by (e0 J) (0≤* (0≤* (nl 64) pQ)
          (0≤+ (0≤+ (nl 65535) (0≤* (nl 1024) pE)) (0≤* (nl 4) (0≤* pE pE))))
    where e0 : ∀ J → + 256 * (J * J * (J * J)) - + 64 * (J * J)
                     ≡ + 64 * (J * J) * (+ 65535 + + 1024 * (J - + 128) + + 4 * ((J - + 128) * (J - + 128)))
          e0 = solve-∀

  a0≤B : a0 ≤ B
  a0≤B = le-by (e1 B C) p0C
    where e1 : ∀ B C → (B - C) + C ≡ B
          e1 = solve-∀

  hc : (B - a0) * (B - a0) ≡ + 16 * B
  hc = e2 J
    where e2 : ∀ J → (+ 256 * (J * J * (J * J)) - (+ 256 * (J * J * (J * J)) - + 64 * (J * J)))
                     * (+ 256 * (J * J * (J * J)) - (+ 256 * (J * J * (J * J)) - + 64 * (J * J)))
                     ≡ + 16 * (+ 256 * (J * J * (J * J)))
          e2 = solve-∀

  8T≥B : B ≤ + 8 * T
  8T≥B = le-by {z = J * J * J * (+ 1792 * (J - + 128) + + 24576)} (e3 (+ 256) J)
           (0≤* (0≤* (0≤* p0J p0J) p0J) (0≤+ (0≤* (nl 1792) pE) (nl 24576)))
    where e3 : ∀ k J → k * (J * J * (J * J)) + J * J * J * (+ 7 * k * (J - + 128) + + 96 * k)
                       ≡ + 8 * (k * (J * J * (J * J)) - + 100 * k * (J * J * J))
          e3 = solve-∀

  P0 : P 0
  P0 = cancelˡ {k = + 8} (+≤+ (s≤s z≤n))
         (ℤ.≤-trans (lowEnd pa0 a0≤B pB1 hc N)
            (ℤ.≤-trans (mulʳ (0≤1 (1≤ZZ pa0 pB1 N)) 8T≥B)
                       (ℤ.≤-reflexive (ℤ.*-assoc (+ 8) T (ZZ a0 B N)))))

  aa-eq : ∀ m → aa m ≡ a0 + + m
  aa-eq zero    = sym (ℤ.+-identityʳ a0)
  aa-eq (suc m) = trans (cong (_+ + 1) (aa-eq m))
                    (trans (ℤ.+-assoc a0 (+ m) (+ 1)) (cong (λ n → a0 + + n) (ℕ.+-comm m 1)))

  aa-nn : ∀ m → 0ℤ ≤ aa m
  aa-nn m = nn-by (aa-eq m) (0≤+ pa0 (nl m))

  castL : + L ≡ + 63 * Q
  castL = trans (ℤ.pos-* 63 (j ℕ.* j)) (cong (+ 63 *_) (ℤ.pos-* j j))
  castM : + M ≡ + 32 * Q
  castM = trans (ℤ.pos-* 32 (j ℕ.* j)) (cong (+ 32 *_) (ℤ.pos-* j j))

  aaL : aa L + Q ≡ B
  aaL = trans (cong (_+ Q) (trans (aa-eq L) (cong (λ z → a0 + z) castL))) (e4 J)
    where e4 : ∀ J → (+ 256 * (J * J * (J * J)) - + 64 * (J * J)) + + 63 * (J * J) + J * J
                     ≡ + 256 * (J * J * (J * J))
          e4 = solve-∀

  MM : + M * + M ≡ + 4 * B
  MM = trans (cong₂ _*_ castM castM) (e5 J)
    where open import Relation.Binary.PropositionalEquality using (cong₂)
          e5 : ∀ J → + 32 * (J * J) * (+ 32 * (J * J)) ≡ + 4 * (+ 256 * (J * J * (J * J)))
          e5 = solve-∀

  hq : + 8 * + M * Q ≤ B
  hq = ℤ.≤-reflexive (trans (cong (λ m → + 8 * m * Q) castM) (e6 J))
    where e6 : ∀ J → + 8 * (+ 32 * (J * J)) * (J * J) ≡ + 256 * (J * J * (J * J))
          e6 = solve-∀

  PL : ¬ P L
  PL h = no4 (ℤ.≤-trans (mulˡ (nl 4) pB1) h4)
    where
    hZ : + 1 ≤ ZZ (aa L) B N
    hZ = 1≤ZZ (aa-nn L) pB1 N
    hi : + 12 * B * ZZ (aa L) B N ≤ + 8 * AA (aa L) B N
    hi = highEnd {aa L} {Q} {B} M K (aa-nn L) pQ pB1 aaL MM hq
    h12 : + 12 * B ≤ + 8 * T
    h12 = cancelʳ _ _ hZ
            (ℤ.≤-trans hi (ℤ.≤-trans (mulˡ (nl 8) h)
                 (ℤ.≤-reflexive (sym (ℤ.*-assoc (+ 8) T (ZZ (aa L) B N))))))
    h8 : + 8 * T ≤ + 8 * B
    h8 = le-by {z = + 8 * (+ 25600 * (J * J * J))} (e7 B (J * J * J)) (0≤* (nl 8) (0≤* (nl 25600) (0≤* (0≤* p0J p0J) p0J)))
      where e7 : ∀ B c → + 8 * (B - + 25600 * c) + + 8 * (+ 25600 * c) ≡ + 8 * B
            e7 = solve-∀
    h4 : + 4 * B ≤ 0ℤ
    h4 = le-by {z = + 8 * B - + 12 * B} (e8 B) (ℤ.i≤j⇒0≤j-i (ℤ.≤-trans h12 h8))
      where e8 : ∀ B → + 4 * B + (+ 8 * B - + 12 * B) ≡ 0ℤ
            e8 = solve-∀


  ----------------------------------------------------------------------
  -- Choice of the grid point

  Q³≥1 : + 1 ≤ Q * Q * Q
  Q³≥1 = 1≤* (1≤* (1≤* p1J p1J) (1≤* p1J p1J)) (1≤* p1J p1J)

  -- The constant 256 is a variable in the solver goals: with the literals 524288 and
  -- 134217728 in the goal the solver needs more than 6 GB.
  hB2 : + 8 * (B * B) ≡ Q * Q * Q * (+ 524288 * Q)
  hB2 = eB (+ 256) Q
    where eB : ∀ k q → + 8 * (k * (q * q) * (k * (q * q))) ≡ q * q * q * (+ 8 * (k * k) * q)
          eB = solve-∀

  hB3 : + 8 * (B * B * B) ≡ Q * Q * Q * (+ 134217728 * (Q * Q * Q))
  hB3 = eV (+ 256) Q
    where eV : ∀ k q → + 8 * (k * (q * q) * (k * (q * q)) * (k * (q * q))) ≡ q * q * q * (+ 8 * (k * k * k) * (q * q * q))
          eV = solve-∀

  Result : Set
  Result = ∃ λ x → (0ℤ ≤ x) × (AA x B N ≤ T * ZZ x B N) × Chosen x B Q C T N

  finish : ∀ m → P m → ¬ P (suc m) → suc m ℕ.≤ L → Result
  finish m pm npm lt = aa m , aa-nn m , pm ,
    chosen {x = aa m} {B = B} {Q = Q} {C = C} {T = T} {N = N} (aa-nn m) pQ pB1 Q³≥1 hB2 hB3 XQ a0≤x pm npm
    where
    X≤aL : aa m + + 1 ≤ aa L
    X≤aL = ℤ.≤-trans (ℤ.≤-reflexive (aa-eq (suc m)))
             (ℤ.≤-trans (ℤ.+-monoʳ-≤ a0 (+≤+ lt)) (ℤ.≤-reflexive (sym (aa-eq L))))
    XQ : (aa m + + 1) + Q ≤ B
    XQ = ℤ.≤-trans (ℤ.+-monoˡ-≤ Q X≤aL) (ℤ.≤-reflexive aaL)
    a0≤x : B - C ≤ aa m
    a0≤x = ℤ.≤-trans (drop-rem {x = a0} {y = + m} refl (nl m)) (ℤ.≤-reflexive (sym (aa-eq m)))

  -- A helper rather than `with`, which would normalise the literals in Result.
  lemma15 : Result
  lemma15 = select (ivt P (λ m → AA (aa m) B N ℤ.≤? T * ZZ (aa m) B N) L P0 PL)
    where
    select : (∃ λ m → P m × ¬ P (suc m) × m ℕ.< L) → Result
    select (m , pm , npm , lt) = finish m pm npm lt
