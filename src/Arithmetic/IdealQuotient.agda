{-# OPTIONS --safe --without-K #-}
-- The quotient ring R/(π) and determinants modulo π.
--
-- For a commutative ring R and π ∈ R, x ≡π y means x = y + π·z for some z.  This is a congruence
-- for + and ·, so the same carrier with ≡π as equality is a commutative ring `R/π`, and the identity map
-- R → R/π is a ring homomorphism.  By `Matrix.Determinant.Hom` the determinant commutes with it, and
-- determinants respect equality of entries, hence
--     M ≡π I entrywise  ⇒  det M ≡π 1                                  (`det-≡π-identity`).
-- Concretely, det(I + π C) = 1 + π x for some x.  For R = ℤ_(p) and π = p this says that a matrix
-- congruent to the identity modulo p has a determinant prime to p (`Tensor.LocalSubrankConverse`).
-- Reference: Atiyah–Macdonald, Introduction to Commutative Algebra, Ch. 1 (quotient rings).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.IdealQuotient {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Algebra.Structures using (IsCommutativeRing; IsRing; IsAbelianGroup; IsGroup; IsMonoid; IsSemigroup; IsMagma)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Relation.Binary using (IsEquivalence)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)

infix 4 _≡π_
_≡π_ : Carrier → Carrier → Set (c ⊔ ℓ)
x ≡π y = Σ[ z ∈ Carrier ] x ≈ y + π * z

private
  lift : ∀ {x y} → x ≈ y → x ≡π y
  lift {x} {y} e = 0# , trans e (trans (sym (+-identityʳ y)) (+-cong refl (sym (zeroʳ π))))

  ≡π-sym : ∀ {x y} → x ≡π y → y ≡π x
  ≡π-sym {x} {y} (z , e) = - z , (begin
    y                       ≈⟨ solve 2 (λ a b → a := (a :+ b) :+ :- b) refl y (π * z) ⟩
    (y + π * z) + - (π * z) ≈⟨ +-cong (sym e) refl ⟩
    x + - (π * z)           ≈⟨ +-congˡ (-‿distribʳ-* π z) ⟩
    x + π * - z             ∎)
    where open import Algebra.Properties.Ring ring using (-‿distribʳ-*)

  ≡π-trans : ∀ {x y u} → x ≡π y → y ≡π u → x ≡π u
  ≡π-trans {x} {y} {u} (z , e) (z′ , e′) = z + z′ , (begin
    x                       ≈⟨ e ⟩
    y + π * z               ≈⟨ +-congʳ e′ ⟩
    (u + π * z′) + π * z    ≈⟨ solve 4 (λ a p b c → (a :+ p :* c) :+ p :* b := a :+ p :* (b :+ c)) refl u π z z′ ⟩
    u + π * (z + z′)        ∎)

  ≡π-+ : ∀ {x x′ y y′} → x ≡π x′ → y ≡π y′ → (x + y) ≡π (x′ + y′)
  ≡π-+ {x} {x′} {y} {y′} (z , e) (z′ , e′) = z + z′ , (begin
    x + y                              ≈⟨ +-cong e e′ ⟩
    (x′ + π * z) + (y′ + π * z′)       ≈⟨ solve 5 (λ a b p c d → (a :+ p :* c) :+ (b :+ p :* d) := (a :+ b) :+ p :* (c :+ d)) refl x′ y′ π z z′ ⟩
    (x′ + y′) + π * (z + z′)           ∎)

  ≡π-* : ∀ {x x′ y y′} → x ≡π x′ → y ≡π y′ → (x * y) ≡π (x′ * y′)
  ≡π-* {x} {x′} {y} {y′} (z , e) (z′ , e′) = z * y′ + x′ * z′ + π * (z * z′) , (begin
    x * y                                    ≈⟨ *-cong e e′ ⟩
    (x′ + π * z) * (y′ + π * z′)             ≈⟨ solve 5 (λ a b p c d → (a :+ p :* c) :* (b :+ p :* d) := a :* b :+ p :* (c :* b :+ a :* d :+ p :* (c :* d))) refl x′ y′ π z z′ ⟩
    x′ * y′ + π * (z * y′ + x′ * z′ + π * (z * z′)) ∎)

  ≡π-neg : ∀ {x y} → x ≡π y → (- x) ≡π (- y)
  ≡π-neg {x} {y} (z , e) = - z , (begin
    - x               ≈⟨ -‿cong e ⟩
    - (y + π * z)     ≈⟨ solve 3 (λ a p c → :- (a :+ p :* c) := :- a :+ p :* (:- c)) refl y π z ⟩
    - y + π * - z     ∎)

-- R/π.
quotient : CommutativeRing c (c ⊔ ℓ)
quotient = record
  { Carrier = Carrier
  ; _≈_ = _≡π_
  ; _+_ = _+_
  ; _*_ = _*_
  ; -_ = -_
  ; 0# = 0#
  ; 1# = 1#
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = lift refl ; sym = ≡π-sym ; trans = ≡π-trans }
                ; ∙-cong = ≡π-+ }
              ; assoc = λ x y z → lift (+-assoc x y z) }
            ; identity = (λ x → lift (+-identityˡ x)) , (λ x → lift (+-identityʳ x)) }
          ; inverse = (λ x → lift (-‿inverseˡ x)) , (λ x → lift (-‿inverseʳ x))
          ; ⁻¹-cong = ≡π-neg }
        ; comm = λ x y → lift (+-comm x y) }
      ; *-cong = ≡π-*
      ; *-assoc = λ x y z → lift (*-assoc x y z)
      ; *-identity = (λ x → lift (*-identityˡ x)) , (λ x → lift (*-identityʳ x))
      ; distrib = (λ x y z → lift (distribˡ x y z)) , (λ x y z → lift (distribʳ x y z)) }
    ; *-comm = λ x y → lift (*-comm x y) }
  }

private
  module Q = CommutativeRing quotient

import Matrix.Determinant quotient as DQ
import Matrix.Determinant R as DR
private
  idHom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing quotient) (λ x → x)
  idHom = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = lift } ; homo = λ x y → lift refl }
          ; ε-homo = lift refl }
        ; *-homo = λ x y → lift refl }
      ; 1#-homo = lift refl }
    ; -‿homo = λ x → lift refl }

import Matrix.Determinant.Hom R quotient (λ x → x) idHom as H
open import Matrix.Base (CommutativeRing.semiring quotient) using (Matrix; I)

-- A matrix congruent to the identity modulo π has determinant congruent to 1.
det-≡π-identity : ∀ {n} (M : Matrix n n) → (∀ i j → M i j ≡π I i j) → DR.det M ≡π 1#
det-≡π-identity {n} M e = Q.trans {DR.det M} {DQ.det M} {1#} (H.det-hom M)
  (Q.trans {DQ.det M} {DQ.det (I {n})} {1#} (DQ.det-cong {n} {M} {I {n}} e) (DQ.det-identity n))
