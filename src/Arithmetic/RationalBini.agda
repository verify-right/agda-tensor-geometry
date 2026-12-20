{-# OPTIONS --safe --without-K #-}
-- Rational specialization of Bini interpolation. Nodes are constructed
-- from the residual degree and power, with no supplied inverses.
module Arithmetic.RationalBini where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s)
import Data.Nat.Properties as N
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Rational.Base using (ℚ; 0ℚ; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; length; []; _∷_; lookup; replicate; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.IntegerRational using (ι; injective)

private
  R = Q.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R

open import Polynomial.ListRing R using (polyRing; Poly; const; coeff)
open import Polynomial.UnitNodeVanishing R using (Sep; Unit; Lt; sep-cons; sep-nil)
open import Arithmetic.VandermondeInverse R using (sub-zero)
open import Tensor.Finite S using (Tensor; Index)
import Tensor.Finite (CommutativeRing.commutativeSemiring polyRing) as PT
open import Tensor.Restriction S using (Restricts)
open import Tensor.Legwise using (module Ops)
open Ops S using (power)
open import Arithmetic.CopyRestriction S using (⟨_⟩⊗_)
open import Arithmetic.Bini R using (bini)

private
  unit : ∀ x → x ≢ 0ℚ → Unit x
  unit x ne = (1/ x) {{≢-nonZero ne}} , Q.*-inverseʳ x {{≢-nonZero ne}}

  point : ℕ → ℚ
  point n = ι (+ suc n)

nodes : ℕ → List ℚ
nodes zero = []
nodes (suc n) = point n ∷ nodes n

size : ∀ n → length (nodes n) ≡ n
size zero = refl
size (suc n) = cong suc (size n)

private
  distinct : ∀ n m → m ≤ n → All (λ b → Unit (b Data.Rational.Base.- point n)) (nodes m)
  distinct n zero le = []
  distinct n (suc m) le = unit _ (λ e → N.<⇒≢ le
    (N.suc-injective (Z.+-injective (injective (sub-zero {a = point m} {point n} e))))) ∷
    distinct n m (N.<⇒≤ le)

separated : ∀ n → Sep (nodes n)
separated zero = sep-nil
separated (suc n) = sep-cons (distinct n n N.≤-refl) (separated n)

units : ∀ n i → Unit (lookup (nodes n) i)
units (suc n) Fin.zero = unit (point n) λ eq → impossible (injective {x = + suc n} {y = + 0} eq)
  where
  impossible : + suc n ≢ + 0
  impossible ()
units (suc n) (Fin.suc i) = units n i

rational-bini : ∀ {b d ds es} (T : Tensor (b ∷ ds)) (U : Tensor (d ∷ es))
  (F : Index (d ∷ es) → Poly) (h D : ℕ) →
  (∀ x → Lt (suc D) (F x)) → (∀ x → coeff (F x) 0 ≡ U x) →
  (M : PT.Maps (d ∷ es) (b ∷ ds)) →
  PT.act M (λ x → const (T x)) PT.≈ᵗ (λ x → replicate h 0ℚ ++ F x) →
  ∀ k → Restricts (⟨ suc (k Data.Nat.Base.* D) ⟩⊗ power T k) (power U k)
rational-bini T U F h D small leading M eq k =
  bini T U F h D small leading M eq k (point n) (nodes n) (size n)
    (separated (suc n)) (units (suc n))
  where n = k Data.Nat.Base.* D
