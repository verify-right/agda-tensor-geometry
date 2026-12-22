{-# OPTIONS --safe --without-K #-}
-- Degree profiles for one and two legs over the integer list polynomials.
--
-- All legs have dimension 1, so a matrix is a single polynomial and the action
-- on the tensor T ≡ 1 multiplies those polynomials. With one leg the only
-- profile of total degree t is (t). With two legs and total degree 1 there are
-- slots 1 1 = 2 profiles, (0,1) and (1,0), in the join order of
-- `MapCoefficient.expand`: the vanishing first exponent first.
--
-- For A = 1 + X and B = 3X the product is 3X + 3X², whose degree-1 coefficient
-- is 3 = 1·3 (profile (0,1)) + 1·0 (profile (1,0)). The second profile
-- contributes zero, which is why a coefficient does not determine a profile.
module Arithmetic.DegreeProfileExpansionExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_)
import Data.Vec.Base as V
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (polyRing; Poly; const; coeff)

private
  Rng = +-*-commutativeRing
  K = CommutativeRing.commutativeSemiring Rng
  P = CommutativeRing.commutativeSemiring polyRing

open import Arithmetic.ListMapDegeneration Rng using (laws)
open import Tensor.Finite K using (Tensor; Index; Maps; act; sum; _≋ᵐ_)
import Tensor.Finite P as F
open import Tensor.Extraction K P laws using (slots)
open import Arithmetic.MapCoefficient K P laws using (expand)
open import Arithmetic.DegreeProfileExpansion K P laws
  using (Profile; one; low; raise; exponents; total; profile-total; build;
         exponents-surjective; select; decode; encode; expand-maps; coeff-profiles)

------------------------------------------------------------------------
-- One leg

-- A = 1 + 2X + 5X², a single 1-by-1 polynomial matrix.
A₁ : F.Matrix 1 1
A₁ _ _ = + 1 ∷ (+ 2 ∷ (+ 5 ∷ []))

Bs : F.Maps (1 ∷ []) (1 ∷ [])
Bs = A₁ F.∷ F.[]

T₁ : Tensor (1 ∷ [])
T₁ _ = + 1

x₁ : Index (1 ∷ [])
x₁ = fzero , tt

-- One leg leaves exactly one slot, and the profile at that slot is (t).
one-leg-slots : slots 0 2 ≡ 1
one-leg-slots = refl

one-leg-profile : decode 0 2 fzero ≡ one {t = 2}
one-leg-profile = refl

one-leg-exponents : exponents (one {t = 2}) ≡ 2 V.∷ V.[]
one-leg-exponents = refl

-- The selected matrix is the degree-2 coefficient, 5.
one-leg-action : act (select Bs (exponents (decode 0 2 fzero))) T₁ x₁ ≡ + 5
one-leg-action = refl

one-leg-expansion :
  sum (λ i → act (select Bs (exponents (decode 0 2 i))) T₁ x₁) ≡
    coeff (F.act Bs (λ i → const (T₁ i)) x₁) 2
one-leg-expansion = coeff-profiles 2 Bs T₁ x₁

------------------------------------------------------------------------
-- Two legs, total degree one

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

two-leg-slots : slots 1 1 ≡ 2
two-leg-slots = refl

-- The left slot has a vanishing first exponent, the right one a positive one.
split-left : decode 1 1 fzero ≡ low (one {t = 1})
split-left = refl

split-right : decode 1 1 (fsuc fzero) ≡ raise (low (one {t = 0}))
split-right = refl

exponents-left : exponents (low (one {t = 1})) ≡ 0 V.∷ (1 V.∷ V.[])
exponents-left = refl

exponents-right : exponents (raise (low (one {t = 0}))) ≡ 1 V.∷ (0 V.∷ V.[])
exponents-right = refl

-- Both exponent vectors have total degree one.
totals : total (exponents (low (one {t = 1}))) ≡ 1 ×
         total (exponents (raise (low (one {t = 0})))) ≡ 1
totals = profile-total (low one) , profile-total (raise (low one))

-- Every exponent vector of total degree one is one of the two profiles.
rebuild-left : build (0 V.∷ (1 V.∷ V.[])) ≡ low (one {t = 1})
rebuild-left = refl

rebuild-right : exponents (build (1 V.∷ (0 V.∷ V.[]))) ≡ 1 V.∷ (0 V.∷ V.[])
rebuild-right = exponents-surjective (1 V.∷ (0 V.∷ V.[]))

-- The maps at the right slot are the coefficients selected by (1,0).
maps-right : proj₁ (expand 1 As) (encode (raise (low (one {t = 0})))) ≋ᵐ
  select As (exponents (raise (low (one {t = 0}))))
maps-right = expand-maps {t = 1} As (raise (low (one {t = 0})))

-- Profile (0,1) contributes 1·3, profile (1,0) contributes 1·0.
act-left : act (select As (exponents (low (one {t = 1})))) T x ≡ + 3
act-left = refl

act-right : act (select As (exponents (raise (low (one {t = 0}))))) T x ≡ + 0
act-right = refl

-- The degree-1 coefficient of (1 + X)·3X is the sum over both profiles.
two-leg-expansion :
  sum (λ i → act (select As (exponents (decode 1 1 i))) T x) ≡
    coeff (F.act As (λ i → const (T i)) x) 1
two-leg-expansion = coeff-profiles 1 As T x

two-leg-value : coeff (F.act As (λ i → const (T i)) x) 1 ≡ + 3
two-leg-value = refl
