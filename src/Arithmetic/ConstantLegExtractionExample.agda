{-# OPTIONS --safe --without-K #-}
-- Deleting a constant leg over ℤ with list-polynomial coefficients
-- (Polynomial.ListRing), for three legs of dimension 1.
--
-- Leg A = 5 is constant: its coefficient is zero at every positive degree.
-- Legs B = 1 + X and C = 2X are not. Deleting A from the enumeration of
-- degree profiles of total degree 2 leaves the profiles of B and C alone:
-- `slots 1 2 = 3` instead of the original `slots 2 2 = 6`, both identified
-- with binomial coefficients by `Arithmetic.SlotCount.slots≡choose`
-- (`reduced-slots`, `original-slots`).
--
-- The profile (1,1,0) puts a positive exponent on A and is excluded: its
-- slot of `expand` acts by the zero tensor (`excluded-zero`). A coefficient
-- does not determine a profile; this computes one excluded slot, not every
-- profile of total degree 2.
--
-- The last-leg case uses a single constant leg D = 7. At positive degree its
-- one slot acts by zero (`last-positive-zero`); at degree zero it keeps the
-- constant (`last-degree-zero`).
module Arithmetic.ConstantLegExtractionExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁)
import Data.Vec.Base as V
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (polyRing; const; coeff)
open import Probability.FixedWeight using (choose)

private
  Rng = +-*-commutativeRing
  K = CommutativeRing.commutativeSemiring Rng
  P = CommutativeRing.commutativeSemiring polyRing

open import Arithmetic.ListMapDegeneration Rng using (laws)
open import Tensor.Finite K using (Tensor; Index; act)
import Tensor.Finite P as F
open import Tensor.Extraction K P laws using (slots)
open import Tensor.Zero K using (IsZero)
open import Arithmetic.MapCoefficient K P laws using (expand)
open import Arithmetic.DegreeProfileExpansion K P laws
  using (Profile; one; low; raise; exponents; encode)
open import Arithmetic.DegreeProfilePruning K P laws
  using (Supports; _∷_; here; profile-zero)
open import Arithmetic.SlotCount K P laws using (slots≡choose)
open import Arithmetic.ConstantLegExtraction K P laws
  using (constant-support; full-supports; drop-constant-leg;
         reduced-count; original-count; positive-degree-zero; degree-zero-retained)

------------------------------------------------------------------------
-- Three legs: A constant, B and C not

-- A = 5, constant.
A : F.Matrix 1 1
A _ _ = const (+ 5)

-- B = 1 + X, C = 2X.
B : F.Matrix 1 1
B _ _ = + 1 ∷ (+ 1 ∷ [])

C : F.Matrix 1 1
C _ _ = + 0 ∷ (+ 2 ∷ [])

As : F.Maps (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ [])
As = B F.∷ (C F.∷ F.[])

combined : F.Maps (1 ∷ 1 ∷ 1 ∷ []) (1 ∷ 1 ∷ 1 ∷ [])
combined = A F.∷ As

T : Tensor (1 ∷ 1 ∷ 1 ∷ [])
T _ = + 1

x : Index (1 ∷ 1 ∷ 1 ∷ [])
x = fzero , (fzero , (fzero , tt))

-- A's coefficient is zero at every positive degree: `const (+ 5)` has an
-- empty tail.
pos-zero-A : ∀ {k} → 0 < k → ∀ (j i : Fin 1) → coeff (A j i) k ≡ + 0
pos-zero-A (s≤s z≤n) j i = refl

------------------------------------------------------------------------
-- Deleting A: both slot counts and the restriction

-- Over (B, C) alone, total degree 2 has 3 profiles; over (A, B, C) it has 6.
reduced-slots : slots 1 2 ≡ choose 3 1
reduced-slots = reduced-count {A = A} As pos-zero-A T 2

original-slots : slots 2 2 ≡ choose 4 2
original-slots = original-count {A = A} As pos-zero-A T 2

reduced-value : slots 1 2 ≡ 3
reduced-value = refl

original-value : slots 2 2 ≡ 6
original-value = refl

------------------------------------------------------------------------
-- A profile with a positive exponent on A is excluded

supports : Supports combined
supports = constant-support pos-zero-A ∷ full-supports As

-- The profile (1,1,0): A at exponent 1, B at exponent 1, C at exponent 0.
excluded-profile : Profile 2 2
excluded-profile = raise (low (raise (low (one {t = 0}))))

excluded-exponents : exponents excluded-profile ≡ 1 V.∷ (1 V.∷ (0 V.∷ V.[]))
excluded-exponents = refl

excluded-zero : act (proj₁ (expand 2 combined) (encode excluded-profile)) T x ≡ + 0
excluded-zero =
  profile-zero combined supports excluded-profile (here (λ ())) T x

------------------------------------------------------------------------
-- The last-leg case: a single constant leg

D : F.Matrix 1 1
D _ _ = const (+ 7)

D-tensor : Tensor (1 ∷ [])
D-tensor _ = + 1

y : Index (1 ∷ [])
y = fzero , tt

pos-zero-D : ∀ {k} → 0 < k → ∀ (j i : Fin 1) → coeff (D j i) k ≡ + 0
pos-zero-D (s≤s z≤n) j i = refl

0<3 : 0 < 3
0<3 = s≤s z≤n

-- At positive degree the only slot acts by the zero tensor.
last-positive-zero :
  act (proj₁ (expand 3 (D F.∷ F.[])) (encode (one {t = 3}))) D-tensor y ≡ + 0
last-positive-zero = positive-degree-zero D pos-zero-D D-tensor 0<3 y

-- At degree zero the only slot keeps the constant 7.
last-degree-zero :
  coeff (F.act (D F.∷ F.[]) (λ i → const (D-tensor i)) y) 0 ≡ + 7
last-degree-zero = refl
