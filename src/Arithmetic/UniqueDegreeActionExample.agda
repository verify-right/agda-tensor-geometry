{-# OPTIONS --safe --without-K #-}
-- A forced degree profile over ℤ with list-polynomial coefficients
-- (Polynomial.ListRing), for two legs of dimension 1.
--
-- Leg one carries A = 1 + X with lower degree 0, so its vanishing hypothesis is
-- vacuous. Leg two carries B = 3X with lower degree 1: the coefficient of B in
-- every degree below 1 is 0, which is `refl` here. The total degree is
-- 0 + 1 = 1, and (0,1) is the only exponent vector of total 1 that meets both
-- lower degrees: the other one, (1,0), asks leg two for its degree-0
-- coefficient.
--
-- The surviving profile acts by 1·3 = 3, the excluded profile acts by 0, and
-- the degree-1 coefficient of the action is 3. This is the arithmetic of
-- `Arithmetic.DegreeProfilePruningExample`; what is added here is that the
-- surviving profile is forced by the lower degrees rather than supplied.
--
-- Without the lower-degree hypotheses the value 3 names no profile: both
-- profiles of total degree 1 contribute to the same coefficient.
module Arithmetic.UniqueDegreeActionExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.List.Base using ([]; _∷_)
import Data.Vec.Base as V
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (polyRing; const; coeff)

private
  Rng = +-*-commutativeRing
  K = CommutativeRing.commutativeSemiring Rng
  P = CommutativeRing.commutativeSemiring polyRing

open import Arithmetic.ListMapDegeneration Rng using (laws)
open import Tensor.Finite K using (Tensor; Index; act)
import Tensor.Finite P as F
open import Tensor.Restriction K using (Restricts)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
open import Arithmetic.DegreeProfileExpansion K P laws
  using (Profile; one; low; raise; exponents; select)
open import Arithmetic.DegreeProfilePruning K P laws using (Outside; select-zero)
import Arithmetic.DegreeProfilePruning K P laws as Pruning
open import Arithmetic.UniqueDegreeAction K P laws
  using (LowerDegrees; []; _∷_; supports; profile; slot;
         coefficient-at-profile; unique-degree-restriction)

------------------------------------------------------------------------
-- The two legs

-- A = 1 + X on the first leg, B = 3X on the second.
A : F.Matrix 1 1
A _ _ = + 1 ∷ (+ 1 ∷ [])

B : F.Matrix 1 1
B _ _ = + 0 ∷ (+ 3 ∷ [])

As : F.Maps (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ [])
As = A F.∷ (B F.∷ F.[])

T : Tensor (1 ∷ 1 ∷ [])
T _ = + 1

x : Index (1 ∷ 1 ∷ [])
x = fzero , (fzero , tt)

------------------------------------------------------------------------
-- The lower degrees: 0 on leg one, 1 on leg two

-- Nothing lies below degree 0, so the hypothesis for leg one is vacuous.
below-A : ∀ {n} → n < 0 → ∀ (j i : Fin 1) → coeff (A j i) n ≡ + 0
below-A ()

-- Below degree 1 only degree 0 remains, where B has coefficient 0.
below-B : ∀ {n} → n < 1 → ∀ (j i : Fin 1) → coeff (B j i) n ≡ + 0
below-B (s≤s z≤n) j i = refl

lower : LowerDegrees As (0 V.∷ (1 V.∷ V.[]))
lower = below-A ∷ (below-B ∷ [])

------------------------------------------------------------------------
-- The one surviving profile

-- `profile` is built from the lower degrees: the exponent vector (0,1).
surviving : Profile 1 1
surviving = profile lower T

surviving-exponents : exponents surviving ≡ 0 V.∷ (1 V.∷ V.[])
surviving-exponents = refl

-- It acts by 1·3 = 3.
surviving-action : act (select As (0 V.∷ (1 V.∷ V.[]))) T x ≡ + 3
surviving-action = refl

-- The other profile of total degree 1 asks leg two for its degree-0
-- coefficient, which is outside the range allowed by the lower degree 1.
excluded-profile : Profile 1 1
excluded-profile = raise (low (one {t = 0}))

excluded-exponents : exponents excluded-profile ≡ 1 V.∷ (0 V.∷ V.[])
excluded-exponents = refl

-- Leg two is asked for its degree-0 coefficient, below its lower degree 1.
outside-excluded : Outside (supports lower) (1 V.∷ (0 V.∷ V.[]))
outside-excluded = Pruning.there (Pruning.here (λ ()))

excluded-action : ∀ y → act (select As (1 V.∷ (0 V.∷ V.[]))) T y ≡ + 0
excluded-action = select-zero (supports lower) outside-excluded T

------------------------------------------------------------------------
-- The coefficient and the restriction

-- The degree-1 coefficient of the action is the action of the surviving
-- profile, and its value is 3.
coefficient : coeff (F.act As (λ i → const (T i)) x) 1 ≡ + 3
coefficient = refl

coefficient-is-profile-action :
  act (select As (0 V.∷ (1 V.∷ V.[]))) T x ≡ coeff (F.act As (λ i → const (T i)) x) 1
coefficient-is-profile-action = coefficient-at-profile lower T x

-- One copy of T restricts to that coefficient, through the slot of `surviving`.
restriction : Restricts (⟨ 1 ⟩⊗ T) (λ y → coeff (F.act As (λ i → const (T i)) y) 1)
restriction = unique-degree-restriction lower T

surviving-slot : slot lower T ≡ fzero
surviving-slot = refl
