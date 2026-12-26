{-# OPTIONS --safe --without-K #-}
-- The ring of elements of a commutative ring that satisfy a predicate closed under
-- 0, 1, addition, multiplication and negation.
--
-- A predicate P on a commutative ring R is a subring predicate (`IsSubring`) when it holds
-- at 0 and 1 and is closed under +, * and unary minus.  Its elements form the commutative
-- ring `Sub` with the equality of R on the underlying values; the ring laws are those of R,
-- and `val` is an injective ring homomorphism.  Equality ignores the proof of membership, so
-- no proof irrelevance is needed.
-- Reference: Atiyah–Macdonald, Introduction to Commutative Algebra, Ch. 1 (subrings).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SubcommutativeRing {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Product.Base using (_,_)

record IsSubring {p} (P : Carrier → Set p) : Set (c ⊔ p) where
  field
    P-0   : P 0#
    P-1   : P 1#
    P-+   : ∀ {x y} → P x → P y → P (x + y)
    P-*   : ∀ {x y} → P x → P y → P (x * y)
    P-neg : ∀ {x} → P x → P (- x)

module _ {p} {P : Carrier → Set p} (S : IsSubring P) where
  open IsSubring S

  record Sub : Set (c ⊔ p) where
    constructor _,ₛ_
    field
      val : Carrier
      mem : P val
  open Sub public

  infix 4 _≈ₛ_
  _≈ₛ_ : Sub → Sub → Set ℓ
  x ≈ₛ y = val x ≈ val y

  open import Algebra.Structures _≈ₛ_ using (IsCommutativeRing)

  0ₛ 1ₛ : Sub
  0ₛ = 0# ,ₛ P-0
  1ₛ = 1# ,ₛ P-1

  infixl 6 _+ₛ_
  infixl 7 _*ₛ_
  _+ₛ_ _*ₛ_ : Sub → Sub → Sub
  (x ,ₛ px) +ₛ (y ,ₛ py) = (x + y) ,ₛ P-+ px py
  (x ,ₛ px) *ₛ (y ,ₛ py) = (x * y) ,ₛ P-* px py

  -ₛ_ : Sub → Sub
  -ₛ (x ,ₛ px) = (- x) ,ₛ P-neg px

  isCommutativeRingₛ : IsCommutativeRing _+ₛ_ _*ₛ_ -ₛ_ 0ₛ 1ₛ
  isCommutativeRingₛ = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record
                  { refl = refl ; sym = sym ; trans = trans }
                ; ∙-cong = +-cong }
              ; assoc = λ x y z → +-assoc (val x) (val y) (val z) }
            ; identity = (λ x → +-identityˡ (val x)) , (λ x → +-identityʳ (val x)) }
          ; inverse = (λ x → -‿inverseˡ (val x)) , (λ x → -‿inverseʳ (val x))
          ; ⁻¹-cong = -‿cong }
        ; comm = λ x y → +-comm (val x) (val y) }
      ; *-cong = *-cong
      ; *-assoc = λ x y z → *-assoc (val x) (val y) (val z)
      ; *-identity = (λ x → *-identityˡ (val x)) , (λ x → *-identityʳ (val x))
      ; distrib = (λ x y z → distribˡ (val x) (val y) (val z))
                , (λ x y z → distribʳ (val x) (val y) (val z))
      }
    ; *-comm = λ x y → *-comm (val x) (val y)
    }

  Subring : CommutativeRing (c ⊔ p) ℓ
  Subring = record { Carrier = Sub ; _≈_ = _≈ₛ_ ; _+_ = _+ₛ_ ; _*_ = _*ₛ_ ; -_ = -ₛ_
                   ; 0# = 0ₛ ; 1# = 1ₛ ; isCommutativeRing = isCommutativeRingₛ }
