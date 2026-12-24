{-# OPTIONS --safe --without-K #-}
-- W₂ over an arbitrary commutative ring R as a `CommutativeRing`, from any `Carry` on R
-- (`Arithmetic.WittLength2Carry`); equality is componentwise ≈.
-- By `Arithmetic.WittLength2CarryInstances` this covers p = 2, 3 over every commutative ring.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.WittLength2CarryBundle {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Structures using (IsEquivalence)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_)
open import Arithmetic.WittLength2Carry R as W using (Carry)

module _ (C : Carry) where
  open Carry C
  private
    _≈₂_ = W._≈₂_ C
    _⊕_ = W._⊕_ C
    _⊗_ = W._⊗_ C
    neg = W.neg C
    𝟘 = W.𝟘 C
    𝟙 = W.𝟙 C
    W₂ = W.W₂ C
    infix 4 _≈₂_
    infixl 6 _⊕_
    infixl 7 _⊗_

  ≈₂-isEquivalence : IsEquivalence _≈₂_
  ≈₂-isEquivalence = record
    { refl = refl , refl
    ; sym = λ (e₀ , e₁) → sym e₀ , sym e₁
    ; trans = λ (e₀ , e₁) (f₀ , f₁) → trans e₀ f₀ , trans e₁ f₁ }

  private
    ≈₂-trans : ∀ {u v w : W₂} → u ≈₂ v → v ≈₂ w → u ≈₂ w
    ≈₂-trans = IsEquivalence.trans ≈₂-isEquivalence

  ⊕-cong : ∀ {a a′ b b′ : W₂} → a ≈₂ a′ → b ≈₂ b′ → a ⊕ b ≈₂ a′ ⊕ b′
  ⊕-cong (e₀ , e₁) (f₀ , f₁) = +-cong e₀ f₀ , +-cong (+-cong e₁ f₁) (carry-cong e₀ f₀)

  ⊗-cong : ∀ {a a′ b b′ : W₂} → a ≈₂ a′ → b ≈₂ b′ → a ⊗ b ≈₂ a′ ⊗ b′
  ⊗-cong (e₀ , e₁) (f₀ , f₁) = *-cong e₀ f₀ ,
    +-cong (+-cong (*-cong (φ-cong e₀) f₁) (*-cong (φ-cong f₀) e₁)) (*-cong (*-cong refl e₁) f₁)

  neg-cong : ∀ {a a′ : W₂} → a ≈₂ a′ → neg a ≈₂ neg a′
  neg-cong (e₀ , e₁) = -‿cong e₀ , +-cong (-‿cong e₁) (-‿cong (carry-cong e₀ (-‿cong e₀)))

  ⊕-inverseˡ : ∀ a → neg a ⊕ a ≈₂ 𝟘
  ⊕-inverseˡ a = ≈₂-trans (W.⊕-comm C (neg a) a) (W.⊕-inverseʳ C a)

  ⊗-distribʳ : ∀ a b d → (b ⊕ d) ⊗ a ≈₂ (b ⊗ a) ⊕ (d ⊗ a)
  ⊗-distribʳ a b d = ≈₂-trans (W.⊗-comm C (b ⊕ d) a)
    (≈₂-trans (W.⊗-distribˡ C a b d) (⊕-cong (W.⊗-comm C a b) (W.⊗-comm C a d)))

  ⊗-identityʳ : ∀ a → a ⊗ 𝟙 ≈₂ a
  ⊗-identityʳ a = ≈₂-trans (W.⊗-comm C a 𝟙) (W.⊗-identityˡ C a)

  W₂-isCommutativeRing : IsCommutativeRing _≈₂_ _⊕_ _⊗_ neg 𝟘 𝟙
  W₂-isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = ≈₂-isEquivalence ; ∙-cong = ⊕-cong }
              ; assoc = W.⊕-assoc C }
            ; identity = W.⊕-identityˡ C , W.⊕-identityʳ C }
          ; inverse = ⊕-inverseˡ , W.⊕-inverseʳ C
          ; ⁻¹-cong = neg-cong }
        ; comm = W.⊕-comm C }
      ; *-cong = ⊗-cong
      ; *-assoc = W.⊗-assoc C
      ; *-identity = W.⊗-identityˡ C , ⊗-identityʳ
      ; distrib = W.⊗-distribˡ C , ⊗-distribʳ }
    ; *-comm = W.⊗-comm C }

  W₂-CommutativeRing : CommutativeRing c ℓ
  W₂-CommutativeRing = record { isCommutativeRing = W₂-isCommutativeRing }
