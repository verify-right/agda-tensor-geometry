{-# OPTIONS --safe --without-K #-}
-- The general-p carry `Arithmetic.WittLength2CarryUniversal.universal-Carry` (φ(x) = x^p, carry = −c_p) agrees with
-- the explicit carries `p2`, `p3` of `Arithmetic.WittLength2CarryInstances` on every commutative ring R:
-- the fields p, φ(x), carry(a,b) are propositionally equal (≈) as functions, with no normalisation beyond
-- ring arithmetic. Hence every W₂ operation built from the two `Carry` records agrees pointwise.
--   p = 2: c₂(a,b) = ab                p = 3: c₃(a,b) = a²b + ab²
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Primality using (Prime; prime?)
open import Relation.Nullary.Decidable using (toWitness)
open import Agda.Builtin.Unit using (tt)
module Arithmetic.WittLength2CarryCompare {c ℓ} (R : CommutativeRing c ℓ) where

open import Arithmetic.WittLength2Carry R using (Carry)

private
  module R = CommutativeRing R
  module C = Carry
  import Polynomial.IntegerSolver R as S
  open S using (_:=_; _:+_; _:*_; _:-_; :-_)

prime2 : Prime 2
prime2 = toWitness {a? = prime? 2} tt

prime3 : Prime 3
prime3 = toWitness {a? = prime? 3} tt

import Arithmetic.WittLength2CarryUniversal 1 prime2 R as U2
import Arithmetic.WittLength2CarryUniversal 2 prime3 R as U3
import Arithmetic.WittLength2CarryInstances R as I

-- Pointwise agreement of two `Carry` records.
record Agree (X Y : Carry) : Set (c Agda.Primitive.⊔ ℓ) where
  field
    p-agree     : C.p X R.≈ C.p Y
    φ-agree     : ∀ x → C.φ X x R.≈ C.φ Y x
    carry-agree : ∀ a b → C.carry X a b R.≈ C.carry Y a b

agree-2 : Agree U2.universal-Carry I.p2
agree-2 = record
  { p-agree = R.+-congˡ (R.+-identityʳ _)
  ; φ-agree = λ x → R.*-congˡ (R.*-identityʳ x)
  ; carry-agree = λ a b → R.trans (R.-‿cong (S.solve 2 (λ a b → ((a :* S.con (+ 1)) :* (b :* S.con (+ 1)) :+ S.con (+ 0)) :+ S.con (+ 0) := a :* b) R.refl a b)) (S.solve 2 (λ a b → :- (a :* b) := S.con (+ 0) :- a :* b) R.refl a b)
  }

agree-3 : Agree U3.universal-Carry I.p3
agree-3 = record
  { p-agree = S.solve 0 (S.con (+ 1) :+ (S.con (+ 1) :+ (S.con (+ 1) :+ S.con (+ 0))) := S.con (+ 1) :+ S.con (+ 1) :+ S.con (+ 1)) R.refl
  ; φ-agree = λ x → S.solve 1 (λ x → x :* (x :* (x :* S.con (+ 1))) := x :* x :* x) R.refl x
  ; carry-agree = λ a b → R.trans
      (R.-‿cong (S.solve 2 (λ a b → ((a :* S.con (+ 1)) :* (b :* (b :* S.con (+ 1))) :+ S.con (+ 0)) :+ (((a :* (a :* S.con (+ 1))) :* (b :* S.con (+ 1)) :+ S.con (+ 0)) :+ S.con (+ 0)) := a :* b :* b :+ a :* a :* b) R.refl a b))
      (S.solve 2 (λ a b → :- (a :* b :* b :+ a :* a :* b) := S.con (+ 0) :- (a :* a :* b :+ a :* b :* b)) R.refl a b)
  }
