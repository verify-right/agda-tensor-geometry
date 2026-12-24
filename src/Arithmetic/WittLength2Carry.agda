{-# OPTIONS --safe --without-K #-}
-- Ring laws of length-two p-typical Witt vectors over an arbitrary commutative ring, from polynomial
-- identities of the carry alone (no ghost map, no torsion-freeness).
--
-- Operations on pairs (x₀, x₁):
--     (x₀,x₁) ⊕ (y₀,y₁) = (x₀ + y₀, x₁ + y₁ + c(x₀,y₀))
--     (x₀,x₁) ⊗ (y₀,y₁) = (x₀y₀,  φ(x₀)·y₁ + φ(y₀)·x₁ + p·x₁y₁)
-- where φ(x) = x^p and the carry c satisfies φ(a+b) + p·c(a,b) = φ(a) + φ(b), as in
-- `Arithmetic.WittLength2`. The ⊕/⊗ laws below use only these carry identities (`Carry`): symmetry,
-- c(0,b) = 0, the cocycle identity c(a,b) + c(a+b,d) = c(b,d) + c(a,b+d), and homogeneity
-- c(ab,ad) = φ(a)·c(b,d). They hold in W₂(ℤ) by `Arithmetic.WittLength2Ring`; here they are hypotheses,
-- discharged for p = 2 and p = 3 over every commutative ring by `Arithmetic.WittLength2Carry.Instances`.
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §5 and §9.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.WittLength2Carry {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; _:-_)
open import Relation.Binary.Reasoning.Setoid setoid

record Carry : Set (c Agda.Primitive.⊔ ℓ) where
  field
    p      : Carrier
    φ      : Carrier → Carrier
    carry  : Carrier → Carrier → Carrier
    φ-cong : ∀ {a b} → a ≈ b → φ a ≈ φ b
    carry-cong : ∀ {a b a' b'} → a ≈ a' → b ≈ b' → carry a b ≈ carry a' b'
    φ-0    : φ 0# ≈ 0#
    φ-1    : φ 1# ≈ 1#
    φ-*    : ∀ a b → φ (a * b) ≈ φ a * φ b
    φ-+    : ∀ a b → φ (a + b) + p * carry a b ≈ φ a + φ b
    c-sym  : ∀ a b → carry a b ≈ carry b a
    c-zero : ∀ b → carry 0# b ≈ 0#
    c-cocycle : ∀ a b d → carry a b + carry (a + b) d ≈ carry b d + carry a (b + d)
    c-hom  : ∀ a b d → carry (a * b) (a * d) ≈ φ a * carry b d

module _ (C : Carry) where
  open Carry C

  W₂ : Set c
  W₂ = Carrier × Carrier

  infix 4 _≈₂_
  _≈₂_ : W₂ → W₂ → Set ℓ
  (x₀ , x₁) ≈₂ (y₀ , y₁) = x₀ ≈ y₀ × x₁ ≈ y₁

  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ _⊗_ : W₂ → W₂ → W₂
  (x₀ , x₁) ⊕ (y₀ , y₁) = x₀ + y₀ , x₁ + y₁ + carry x₀ y₀
  (x₀ , x₁) ⊗ (y₀ , y₁) = x₀ * y₀ , φ x₀ * y₁ + φ y₀ * x₁ + p * x₁ * y₁

  𝟘 𝟙 : W₂
  𝟘 = 0# , 0#
  𝟙 = 1# , 0#

  neg : W₂ → W₂
  neg (x₀ , x₁) = - x₀ , - x₁ - carry x₀ (- x₀)

  ⊕-comm : ∀ a b → a ⊕ b ≈₂ b ⊕ a
  ⊕-comm (x₀ , x₁) (y₀ , y₁) = +-comm x₀ y₀ ,
    trans (S.solve 3 (λ x y c → x :+ y :+ c := y :+ x :+ c) refl x₁ y₁ (carry x₀ y₀))
          (+-cong refl (c-sym x₀ y₀))

  ⊕-assoc : ∀ a b d → (a ⊕ b) ⊕ d ≈₂ a ⊕ (b ⊕ d)
  ⊕-assoc (x₀ , x₁) (y₀ , y₁) (z₀ , z₁) = +-assoc x₀ y₀ z₀ ,
    (begin
       (x₁ + y₁ + carry x₀ y₀) + z₁ + carry (x₀ + y₀) z₀
         ≈⟨ S.solve 5 (λ x y z c d → (x :+ y :+ c) :+ z :+ d := x :+ y :+ z :+ (c :+ d)) refl
              x₁ y₁ z₁ (carry x₀ y₀) (carry (x₀ + y₀) z₀) ⟩
       x₁ + y₁ + z₁ + (carry x₀ y₀ + carry (x₀ + y₀) z₀)
         ≈⟨ +-cong refl (c-cocycle x₀ y₀ z₀) ⟩
       x₁ + y₁ + z₁ + (carry y₀ z₀ + carry x₀ (y₀ + z₀))
         ≈⟨ S.solve 5 (λ x y z c d → x :+ y :+ z :+ (c :+ d) := x :+ (y :+ z :+ c) :+ d) refl
              x₁ y₁ z₁ (carry y₀ z₀) (carry x₀ (y₀ + z₀)) ⟩
       x₁ + (y₁ + z₁ + carry y₀ z₀) + carry x₀ (y₀ + z₀) ∎)

  ⊕-identityˡ : ∀ a → 𝟘 ⊕ a ≈₂ a
  ⊕-identityˡ (y₀ , y₁) = +-identityˡ y₀ ,
    trans (+-cong refl (c-zero y₀)) (trans (+-identityʳ _) (+-identityˡ y₁))

  ⊕-identityʳ : ∀ a → a ⊕ 𝟘 ≈₂ a
  ⊕-identityʳ a = trans-× (⊕-comm a 𝟘) (⊕-identityˡ a)
    where trans-× : ∀ {u v w} → u ≈₂ v → v ≈₂ w → u ≈₂ w
          trans-× (e₀ , e₁) (f₀ , f₁) = trans e₀ f₀ , trans e₁ f₁

  ⊕-inverseʳ : ∀ a → a ⊕ neg a ≈₂ 𝟘
  ⊕-inverseʳ (x₀ , x₁) = -‿inverseʳ x₀ ,
    S.solve 2 (λ x c → x :+ (S.:-_ x :- c) :+ c := S.con (+ 0)) refl x₁ (carry x₀ (- x₀))

  ⊗-comm : ∀ a b → a ⊗ b ≈₂ b ⊗ a
  ⊗-comm (x₀ , x₁) (y₀ , y₁) = *-comm x₀ y₀ ,
    S.solve 5 (λ fx fy x y q → fx :* y :+ fy :* x :+ q :* x :* y := fy :* x :+ fx :* y :+ q :* y :* x) refl
      (φ x₀) (φ y₀) x₁ y₁ p

  ⊗-identityˡ : ∀ a → 𝟙 ⊗ a ≈₂ a
  ⊗-identityˡ (y₀ , y₁) = *-identityˡ y₀ ,
    trans (+-cong (+-cong (*-cong φ-1 refl) refl) refl)
          (S.solve 3 (λ y f q → S.con (+ 1) :* y :+ f :* S.con (+ 0) :+ q :* S.con (+ 0) :* y := y) refl
             y₁ (φ y₀) p)

  ⊗-zeroˡ : ∀ a → 𝟘 ⊗ a ≈₂ 𝟘
  ⊗-zeroˡ (y₀ , y₁) = zeroˡ y₀ ,
    trans (+-cong (+-cong (*-cong φ-0 refl) refl) refl)
          (S.solve 3 (λ y f q → S.con (+ 0) :* y :+ f :* S.con (+ 0) :+ q :* S.con (+ 0) :* y := S.con (+ 0)) refl
             y₁ (φ y₀) p)

  ⊗-assoc : ∀ a b d → (a ⊗ b) ⊗ d ≈₂ a ⊗ (b ⊗ d)
  ⊗-assoc (x₀ , x₁) (y₀ , y₁) (z₀ , z₁) = *-assoc x₀ y₀ z₀ ,
    trans (+-cong (+-cong (*-cong (φ-* x₀ y₀) refl) refl) refl)
     (trans (S.solve 7 (λ fx fy fz x y z q →
        (fx :* fy) :* z :+ fz :* (fx :* y :+ fy :* x :+ q :* x :* y) :+ q :* (fx :* y :+ fy :* x :+ q :* x :* y) :* z
        := fx :* (fy :* z :+ fz :* y :+ q :* y :* z) :+ (fy :* fz) :* x :+ q :* x :* (fy :* z :+ fz :* y :+ q :* y :* z))
        refl (φ x₀) (φ y₀) (φ z₀) x₁ y₁ z₁ p)
      (sym (+-cong (+-cong refl (*-cong (φ-* y₀ z₀) refl)) refl)))

  φ-+′ : ∀ a b → φ (a + b) ≈ φ a + φ b - p * carry a b
  φ-+′ a b = trans (sym (+-identityʳ _))
    (trans (+-cong refl (sym (-‿inverseʳ (p * carry a b))))
      (trans (sym (+-assoc _ _ _)) (+-cong (φ-+ a b) refl)))

  ⊗-distribˡ : ∀ a b d → a ⊗ (b ⊕ d) ≈₂ (a ⊗ b) ⊕ (a ⊗ d)
  ⊗-distribˡ (x₀ , x₁) (y₀ , y₁) (z₀ , z₁) = distribˡ x₀ y₀ z₀ ,
    trans (+-cong (+-cong refl (*-cong (φ-+′ y₀ z₀) refl)) refl)
     (trans (S.solve 8 (λ fx fy fz x y z q c →
        fx :* (y :+ z :+ c) :+ (fy :+ fz :- q :* c) :* x :+ q :* x :* (y :+ z :+ c)
        := (fx :* y :+ fy :* x :+ q :* x :* y) :+ (fx :* z :+ fz :* x :+ q :* x :* z) :+ fx :* c)
        refl (φ x₀) (φ y₀) (φ z₀) x₁ y₁ z₁ p (carry y₀ z₀))
      (+-cong refl (sym (c-hom x₀ y₀ z₀))))
