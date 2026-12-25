{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ)

-- Tensor form of the finite shifted fermion crossing.
--
-- For a `ShiftedFactorization rP rM` (`FermionShiftedCrossing`), with the four legs (i,y,j,z) of
-- `Fin size × Fin N × Fin size × Fin N`:
--   T⁺ = flat plus,   T⁻ = swapped minus  (partial transpose of `flat minus` in y,z),
--   shifted-identity : T⁺ + T⁻ ≈ δ(i,j) δ(y,z)                        (the `works` field),
--   plus-factor      : Factor rP (T⁺)   across (i,y)|(j,z),
--   minus-factor     : Factor rM (flat minus) across (i,y)|(j,z), and T⁻ is `flat minus` with
--                      y and z exchanged, so `minus-factor` is the factorization of T⁻ across (i,z)|(j,y).
-- With rP = (H+1)³ P and rM = (H+1)³ Q (`shifted-crossing-count`) these are the two channel bounds.
--
-- `size` counts the nonempty states of energy ≤ H; `size-<-D`: size < D n H (the vacuum is the
-- missing state). Equality `size ≡ D n H` is false.
--
-- Constructive counterpart of `Fermion.finite_factorization` (FermionTensor.lean) and
-- `Fermion.exists_integral_factors` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionTensor.lean
-- Differences from the Lean: the factorization is the ring-generic `Tensor.CutRank.Factor` (no field
-- or rank function), and no `Fintype.card` equality; the state-count bound is an inequality.
module Arithmetic.FermionShiftedFactors {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (H E : ℕ) (s : ℤ) where

private module RR = CommutativeRing R
open import Arithmetic.FermionStateBridge R {n} H using (size)
open import Arithmetic.FermionPairedData R {n} H E s using (N; P; Q; xsP; xsM)
open import Arithmetic.FermionShiftedCrossing R {n} H E s using (ShiftedFactorization; shifted-crossing; shifted-crossing-count)
open import Arithmetic.FermionCoefficientIdentity n using (Crossing; enumℤ)
open import Data.Product.Base using (_×_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (_*_; _^_)
open import Arithmetic.CrossingFlatten RR.commutativeSemiring using (flat; swapped; wires; flat-factor; flat-works)
open import Tensor.Finite RR.commutativeSemiring using (Tensor; _≈ᵗ_)
open import Tensor.CutRank RR.commutativeSemiring using (Factor)
open import Data.List.Base using (_∷_; []; length)
open import Data.Nat.Base using (_<_; _≤_; zero; suc)
open import Data.Vec.Base using (replicate)
open import Data.Bool.Base using (false)
open import Data.Fin.Subset.Properties using (∣⊥∣≡0)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Data.Empty
import Level
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
import Data.Nat.Properties as ℕP
open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (energy; weightFrom; enumerate; complete)
open import Arithmetic.FermionStateBridge R {n} H using (states; states-all; unique-states)
open import Arithmetic.FermionStateCount using (D; Unique-enumerate)
open import Arithmetic.ListCardinality using (length-⊆)

module _ {rP rM : ℕ} (sf : ShiftedFactorization rP rM) where
  open ShiftedFactorization sf

  T⁺ T⁻ : Tensor (size ∷ N ∷ size ∷ N ∷ [])
  T⁺ = flat plus
  T⁻ = swapped minus

  shifted-identity : (λ x → RR._+_ (T⁺ x) (T⁻ x)) ≈ᵗ wires size N
  shifted-identity = flat-works {f = plus} {g = minus} works

  plus-factor : Factor {size ∷ N ∷ []} {size ∷ N ∷ []} rP T⁺
  plus-factor = flat-factor plus

  minus-factor : Factor {size ∷ N ∷ []} {size ∷ N ∷ []} rM (flat minus)
  minus-factor = flat-factor minus

------------------------------------------------------------------------
-- State counts

private
  weight-vacuum : ∀ p m → weightFrom p (replicate m false) ≡ 0
  weight-vacuum p zero = refl
  weight-vacuum p (suc m) = weight-vacuum (suc p) m

  vacuum∉states : replicate n false ∈ states n → Data.Empty.⊥
  vacuum∉states mem = ℕP.<-irrefl (sym (∣⊥∣≡0 n)) (proj₁ (All.lookup (states-all n) mem))

-- The nonempty states of energy ≤ H, together with the vacuum, are distinct states of energy ≤ H.
size-<-D : size < D n H
size-<-D = length-⊆ {xs = replicate n false ∷ states n} (vac-fresh ∷ unique-states n) incl
  where
  vac-fresh : All (λ x → replicate n false ≡ x → Data.Empty.⊥) (states n)
  vac-fresh = All.tabulate (λ {x} mem eq → vacuum∉states (subst (_∈ states n) (sym eq) mem))
  incl : ∀ {z} → z ∈ replicate n false ∷ states n → z ∈ enumerate {n} H
  incl (here refl) = complete {n} H _ (ℕP.≤-trans (ℕP.≤-reflexive (weight-vacuum 0 n)) ℕ.z≤n)
  incl (there mem) = complete {n} H _ (proj₂ (proj₂ (All.lookup (states-all n) mem)))

-- The three conclusions for any factorization with channel counts rP, rM.
ShiftedFlattening : ∀ {rP rM} → ShiftedFactorization rP rM → Set (c Level.⊔ ℓ)
ShiftedFlattening {rP} {rM} sf =
  (λ x → RR._+_ (T⁺ sf x) (T⁻ sf x)) ≈ᵗ wires size N
  × Factor {size ∷ N ∷ []} {size ∷ N ∷ []} rP (T⁺ sf)
  × Factor {size ∷ N ∷ []} {size ∷ N ∷ []} rM (flat (ShiftedFactorization.minus sf))

shifted-flattening : ∀ {rP rM} (sf : ShiftedFactorization rP rM) → ShiftedFlattening sf
shifted-flattening sf = shifted-identity sf , plus-factor sf , minus-factor sf

-- Under the Laurent crossing identity: T⁺ + T⁻ = δδ, T⁺ has (H+1)³ P channels and T⁻ (H+1)³ Q.
finite-shifted-crossing : (cr : Crossing) →
  ShiftedFlattening {suc H ^ 3 * P} {suc H ^ 3 * Q} (shifted-crossing-count (shifted-crossing cr))
finite-shifted-crossing cr = shifted-flattening (shifted-crossing-count (shifted-crossing cr))

-- Channel counts are state counts: P = D n B when the bound B = E+H+2s ≥ 0, N = D n E.
length-enumℤ : ∀ {B b} → B ≡ + b → length (enumℤ B) ≡ D n b
length-enumℤ refl = refl

N≡D : N ≡ D n E
N≡D = refl
