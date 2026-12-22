{-# OPTIONS --safe --without-K #-}
-- Pruning degree profiles over ℤ with list-polynomial coefficients
-- (Polynomial.ListRing), for two legs of dimension 1.
--
-- Leg one carries A = 1 + X, leg two carries B = 3X. Total degree 1 leaves two
-- profiles, (0,1) and (1,0). The support of leg two is {1}: B has coefficient 0
-- in every other degree, which is `refl` here. Profile (1,0) asks leg two for
-- its degree-0 coefficient, so it leaves that support (`outside-right`) and
-- acts by the zero tensor (`right-zero`). Profile (0,1) stays inside both
-- supports and acts by 1·3 = 3 (`left-action`).
--
-- The surviving slot is supplied as the injection `e`, and
-- `pruned-restriction` presents the degree-1 coefficient of the action as a
-- restriction of one copy of T. Both profiles contribute to that coefficient;
-- the computation does not claim that the value 3 names a unique profile.
module Arithmetic.DegreeProfilePruningExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_)
import Data.Vec.Base as V
open import Data.Product.Base using (_,_; proj₁)
open import Data.Unit.Base using (tt)
open import Data.Unit.Polymorphic using (⊤)
open import Data.Empty using (⊥-elim)
open import Level using (0ℓ)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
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
open import Arithmetic.MapCoefficient K P laws using (expand)
open import Arithmetic.DegreeProfileExpansion K P laws
  using (Profile; one; low; raise; exponents; encode; decode)
open import Arithmetic.DegreeProfilePruning K P laws
  using (LegSupport; Supports; []; _∷_; Outside; here; there;
         profile-zero; pruned-restriction)

------------------------------------------------------------------------
-- The two legs and their supports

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

-- Leg one is left unconstrained: every exponent lies in its support, so the
-- proof of vanishing outside it is vacuous.
support-A : LegSupport {0ℓ} A
support-A = record { Supp = λ _ → ⊤ ; off = λ no → ⊥-elim (no _) }

-- Leg two is supported in degree 1 alone. Outside that degree the coefficient
-- of B is zero by computation.
B-off : ∀ {n} → n ≢ 1 → ∀ (j i : Fin 1) → coeff (B j i) n ≡ + 0
B-off {zero}        no j i = refl
B-off {suc zero}    no j i = ⊥-elim (no refl)
B-off {suc (suc n)} no j i = refl

support-B : LegSupport {0ℓ} B
support-B = record { Supp = λ n → n ≡ 1 ; off = B-off }

supports : Supports As
supports = support-A ∷ (support-B ∷ [])

------------------------------------------------------------------------
-- The excluded profile

right : Profile 1 1
right = raise (low (one {t = 0}))

-- (1,0) asks leg two for its degree-0 coefficient, which is outside {1}.
outside-right : Outside supports (exponents right)
outside-right = there (here (λ ()))

-- Hence the slot of `expand` named by (1,0) acts by the zero tensor.
right-zero : ∀ y → act (proj₁ (expand 1 As) (encode right)) T y ≡ + 0
right-zero = profile-zero As supports right outside-right T

-- The other profile of total degree 1 stays inside both supports and keeps a
-- nonzero action, 1·3.
left : Profile 1 1
left = low (one {t = 1})

left-action : act (proj₁ (expand 1 As) (encode left)) T x ≡ + 3
left-action = refl

------------------------------------------------------------------------
-- Restricting to the one surviving slot

-- Slot `fzero` is the profile (0,1); slot `fsuc fzero` is the excluded (1,0).
e : Fin 1 → Fin 2
e fzero = fzero

e-inj : ∀ {i j} → e i ≡ e j → i ≡ j
e-inj {fzero} {fzero} _ = refl

excluded : ∀ j → (∀ i → j ≢ e i) →
  Outside supports (exponents (decode 1 1 j))
excluded fzero        ne = ⊥-elim (ne fzero refl)
excluded (fsuc fzero) ne = outside-right

pruned : Restricts (⟨ 1 ⟩⊗ T) (λ y → coeff (F.act As (λ i → const (T i)) y) 1)
pruned = pruned-restriction 1 As supports T e e-inj excluded

-- Both profiles contribute to the degree-1 coefficient; its value is 3.
coefficient-value : coeff (F.act As (λ i → const (T i)) x) 1 ≡ + 3
coefficient-value = refl
