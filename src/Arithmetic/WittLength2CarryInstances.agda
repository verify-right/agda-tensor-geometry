{-# OPTIONS --safe --without-K #-}
-- The carry interface of `Arithmetic.WittLength2Carry` for p = 2 and p = 3 over every commutative ring
-- (in particular 𝔽₂ and 𝔽₃, where W₂(𝔽_p) ≅ ℤ/p²). Every field is a polynomial identity in the ring.
--   p = 2: φ(x) = x²,  c(a,b) = -ab
--   p = 3: φ(x) = x³,  c(a,b) = -(a²b + ab²)
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.WittLength2CarryInstances {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; _:-_)
open import Arithmetic.WittLength2Carry R

p2 : Carry
p2 = record
  { p = 1# + 1#
  ; φ = λ x → x * x
  ; carry = λ a b → 0# - a * b
  ; φ-cong = λ e → *-cong e e
  ; carry-cong = λ ea eb → +-cong refl (-‿cong (*-cong ea eb))
  ; φ-0 = zeroˡ 0#
  ; φ-1 = *-identityˡ 1#
  ; φ-* = λ a b → S.solve 2 (λ a b → (a :* b) :* (a :* b) := (a :* a) :* (b :* b)) refl a b
  ; φ-+ = λ a b → S.solve 2 (λ a b → (a :+ b) :* (a :+ b) :+ (S.con (+ 1) :+ S.con (+ 1)) :* (S.con (+ 0) :- a :* b) := a :* a :+ b :* b) refl a b
  ; c-sym = λ a b → +-cong refl (-‿cong (*-comm a b))
  ; c-zero = λ b → S.solve 1 (λ b → S.con (+ 0) :- S.con (+ 0) :* b := S.con (+ 0)) refl b
  ; c-cocycle = λ a b d → S.solve 3 (λ a b d → (S.con (+ 0) :- a :* b) :+ (S.con (+ 0) :- (a :+ b) :* d) := (S.con (+ 0) :- b :* d) :+ (S.con (+ 0) :- a :* (b :+ d))) refl a b d
  ; c-hom = λ a b d → S.solve 3 (λ a b d → S.con (+ 0) :- (a :* b) :* (a :* d) := (a :* a) :* (S.con (+ 0) :- b :* d)) refl a b d
  }

p3 : Carry
p3 = record
  { p = 1# + 1# + 1#
  ; φ = λ x → x * x * x
  ; carry = λ a b → 0# - (a * a * b + a * b * b)
  ; φ-cong = λ e → *-cong (*-cong e e) e
  ; carry-cong = λ ea eb → +-cong refl (-‿cong (+-cong (*-cong (*-cong ea ea) eb) (*-cong (*-cong ea eb) eb)))
  ; φ-0 = trans (*-cong (zeroˡ 0#) refl) (zeroˡ 0#)
  ; φ-1 = trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ 1#)
  ; φ-* = λ a b → S.solve 2 (λ a b → (a :* b) :* (a :* b) :* (a :* b) := (a :* a :* a) :* (b :* b :* b)) refl a b
  ; φ-+ = λ a b → S.solve 2 (λ a b → (a :+ b) :* (a :+ b) :* (a :+ b) :+ (S.con (+ 1) :+ S.con (+ 1) :+ S.con (+ 1)) :* (S.con (+ 0) :- (a :* a :* b :+ a :* b :* b)) := a :* a :* a :+ b :* b :* b) refl a b
  ; c-sym = λ a b → S.solve 2 (λ a b → S.con (+ 0) :- (a :* a :* b :+ a :* b :* b) := S.con (+ 0) :- (b :* b :* a :+ b :* a :* a)) refl a b
  ; c-zero = λ b → S.solve 1 (λ b → S.con (+ 0) :- (S.con (+ 0) :* S.con (+ 0) :* b :+ S.con (+ 0) :* b :* b) := S.con (+ 0)) refl b
  ; c-cocycle = λ a b d → S.solve 3 (λ a b d →
      (S.con (+ 0) :- (a :* a :* b :+ a :* b :* b)) :+ (S.con (+ 0) :- ((a :+ b) :* (a :+ b) :* d :+ (a :+ b) :* d :* d))
      := (S.con (+ 0) :- (b :* b :* d :+ b :* d :* d)) :+ (S.con (+ 0) :- (a :* a :* (b :+ d) :+ a :* (b :+ d) :* (b :+ d)))) refl a b d
  ; c-hom = λ a b d → S.solve 3 (λ a b d →
      S.con (+ 0) :- ((a :* b) :* (a :* b) :* (a :* d) :+ (a :* b) :* (a :* d) :* (a :* d))
      := (a :* a :* a) :* (S.con (+ 0) :- (b :* b :* d :+ b :* d :* d))) refl a b d
  }
