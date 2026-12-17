{-# OPTIONS --safe --without-K #-}
-- ℤ with congruence modulo m (x ≈ y ⇔ m ∣ x − y) as a commutative ring (`ℤmod`).
-- Every ring law of ℤ holds up to ≡, hence up to ≈ (`lift`); the congruences follow from
-- closure of m·ℤ under +, − and multiplication by integers. `char`: m·1 ≈ 0.
open import Data.Integer.Base using (ℤ)
module Arithmetic.IntegerModRing (m : ℤ) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base using (_+_; _-_; _*_; -_; 0ℤ; 1ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-refl; ∣m∣n⇒∣m+n; ∣m⇒∣-m; ∣n⇒∣m*n; ∣m⇒∣m*n; divides)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; cong; cong₂)
open import Relation.Binary.Structures using (IsEquivalence)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures (λ x y → m ∣ (x - y)) using (IsCommutativeRing)
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:-_; _:*_; :-_)

infix 4 _≈_
_≈_ : ℤ → ℤ → Set
x ≈ y = m ∣ (x - y)

private
  ∣0 : m ∣ 0ℤ
  ∣0 = divides 0ℤ (P.sym (ZP.*-zeroˡ m))

  ∣-resp : ∀ {a b} → a ≡ b → m ∣ a → m ∣ b
  ∣-resp P.refl d = d

lift : ∀ {x y} → x ≡ y → x ≈ y
lift {x} P.refl = ∣-resp (P.sym (ZP.+-inverseʳ x)) ∣0

private
  sym′ : ∀ {x y} → x ≈ y → y ≈ x
  sym′ {x} {y} d = ∣-resp (S.solve 2 (λ x y → :- (x :- y) := y :- x) P.refl x y) (∣m⇒∣-m d)

  trans′ : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
  trans′ {x} {y} {z} d e = ∣-resp (S.solve 3 (λ x y z → (x :- y) :+ (y :- z) := x :- z) P.refl x y z) (∣m∣n⇒∣m+n d e)

  +-cong′ : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x + y) ≈ (x′ + y′)
  +-cong′ {x} {x′} {y} {y′} d e = ∣-resp (S.solve 4 (λ x x′ y y′ → (x :- x′) :+ (y :- y′) := (x :+ y) :- (x′ :+ y′)) P.refl x x′ y y′) (∣m∣n⇒∣m+n d e)

  *-cong′ : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x * y) ≈ (x′ * y′)
  *-cong′ {x} {x′} {y} {y′} d e = ∣-resp (S.solve 4 (λ x x′ y y′ → (x :- x′) :* y :+ x′ :* (y :- y′) := x :* y :- x′ :* y′) P.refl x x′ y y′) (∣m∣n⇒∣m+n (∣m⇒∣m*n y d) (∣n⇒∣m*n x′ e))

  neg-cong′ : ∀ {x y} → x ≈ y → (- x) ≈ (- y)
  neg-cong′ {x} {y} d = ∣-resp (S.solve 2 (λ x y → :- (x :- y) := (:- x) :- (:- y)) P.refl x y) (∣m⇒∣-m d)

  isEq : IsEquivalence _≈_
  isEq = record { refl = λ {x} → lift {x} P.refl ; sym = λ {x} {y} → sym′ {x} {y} ; trans = λ {x} {y} {z} → trans′ {x} {y} {z} }

isCommutativeRing : IsCommutativeRing _+_ _*_ -_ 0ℤ 1ℤ
isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = isEq ; ∙-cong = λ {x} {x′} {y} {y′} → +-cong′ {x} {x′} {y} {y′} }
            ; assoc = λ x y z → lift (ZP.+-assoc x y z) }
          ; identity = (λ x → lift (ZP.+-identityˡ x)) , (λ x → lift (ZP.+-identityʳ x)) }
        ; inverse = (λ x → lift (ZP.+-inverseˡ x)) , (λ x → lift (ZP.+-inverseʳ x))
        ; ⁻¹-cong = λ {x} {y} → neg-cong′ {x} {y} }
      ; comm = λ x y → lift (ZP.+-comm x y) }
    ; *-cong = λ {x} {x′} {y} {y′} → *-cong′ {x} {x′} {y} {y′}
    ; *-assoc = λ x y z → lift (ZP.*-assoc x y z)
    ; *-identity = (λ x → lift (ZP.*-identityˡ x)) , (λ x → lift (ZP.*-identityʳ x))
    ; distrib = (λ x y z → lift (ZP.*-distribˡ-+ x y z)) , (λ x y z → lift (ZP.*-distribʳ-+ x y z)) }
  ; *-comm = λ x y → lift (ZP.*-comm x y) }

ℤmod : CommutativeRing _ _
ℤmod = record { isCommutativeRing = isCommutativeRing }
