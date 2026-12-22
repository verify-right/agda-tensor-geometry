{-# OPTIONS --safe --without-K #-}
-- Integer nodes in ℚ with unit differences.
--
-- `nodes k m = [k, k+1, …, k+m−1]` as rationals.  Every difference of two distinct nodes is a nonzero
-- integer z, whose inverse 1/z lies in ℚ, so the list is `Polynomial.UnitNodeVanishing.Sep`
-- (`sep-nodes`): the hypothesis `sep` of `Arithmetic.SquarePlacedValue` over a field of characteristic 0.
module Arithmetic.RationalNodes where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (<-irrefl; <⇒≢; m<n⇒m<1+n)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; -_; _*_; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
import Arithmetic.IntegerRational as IR
open import Polynomial.UnitNodeVanishing Q.+-*-commutativeRing using (Sep; sep-nil; sep-cons; Unit)

nodes : ℕ → ℕ → List ℚ
nodes k zero = []
nodes k (suc m) = IR.ι (+ k) ∷ nodes (suc k) m

length-nodes : ∀ k m → length (nodes k m) ≡ m
length-nodes k zero = refl
length-nodes k (suc m) = cong suc (length-nodes (suc k) m)

-- The integer z ≠ 0 is a unit in ℚ.
unit-ι : ∀ z → z ≢ + 0 → Unit (IR.ι z)
unit-ι z nz = 1/_ (IR.ι z) {{≢-nonZero nz′}} , Q.*-inverseʳ (IR.ι z) {{≢-nonZero nz′}}
  where
  nz′ : IR.ι z ≢ 0ℚ
  nz′ e = nz (IR.injective {y = + 0} e)

unit-difference : ∀ k j → k < j → Unit (IR.ι (+ j) + (- IR.ι (+ k)))
unit-difference k j lt = subst-unit (trans (IR.+-homo (+ j) (ℤ.- (+ k))) (cong (λ w → IR.ι (+ j) + w) (IR.-‿homo (+ k))))
  (unit-ι (+ j ℤ.+ ℤ.- (+ k)) nz)
  where
  subst-unit : ∀ {x y} → y ≡ x → Unit y → Unit x
  subst-unit refl u = u
  nz : + j ℤ.+ ℤ.- (+ k) ≢ + 0
  nz e = <⇒≢ lt (sym (ℤP.+-injective (ℤP.i-j≡0⇒i≡j (+ j) (+ k) e)))

all-units : ∀ k j m → k < j → All (λ b → Unit (b + (- IR.ι (+ k)))) (nodes j m)
all-units k j zero lt = []
all-units k j (suc m) lt = unit-difference k j lt ∷ all-units k (suc j) m (m<n⇒m<1+n lt)

sep-nodes : ∀ k m → Sep (nodes k m)
sep-nodes k zero = sep-nil
sep-nodes k (suc m) = sep-cons (all-units k (suc k) m (s≤s (Data.Nat.Properties.≤-refl))) (sep-nodes (suc k) m)
