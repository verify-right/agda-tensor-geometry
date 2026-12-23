{-# OPTIONS --safe --without-K #-}
-- Tensors with n legs form a commutative semiring up to restriction-equivalence.
--
-- Elements are placed tensors, a shape (v₁, …, vₙ) with a tensor of that shape.
--   ≳   restriction  (X ≳ Y  means  Restricts X Y, "X restricts to Y")
--   ≃   restriction-equivalence  X ≳ Y and Y ≳ X
--   ⊕   legwise direct sum, unit 𝟎 = the zero tensor on (0, …, 0)
--   ⊗   legwise Kronecker product, unit 𝟏 = the scalar 1 on (1, …, 1)
-- The semiring laws hold as pairs of restrictions with explicit witnesses:
-- Arithmetic.TensorDirectLaws (⊕), Arithmetic.TensorKronLaws (⊗), Arithmetic.TensorDistributivity.
-- The shapes of the two sides differ (d·(e+f) against d·e + d·f, etc.), so the laws are not equalities
-- of placed tensors.  With ≃ as equality they give a `CommutativeSemiring` whose preorder ≳ is monotone
-- for ⊕ and ⊗, the hypotheses of Algebra.CatalyticOrder.
-- This is the semiring of tensors modulo restriction-equivalence of Christandl, Vrana, Zuiddam,
-- J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851, for tensors with a fixed number of legs.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
module Arithmetic.TensorRestrictionSemiring {c ℓ} (R : CommutativeSemiring c ℓ) (n : ℕ) where

open import Level using (_⊔_)
open import Data.Nat.Base using () renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Vec.Base using (Vec; toList; replicate)
open import Data.Product.Base using (_,_)
open import Algebra.Structures using (IsCommutativeSemiring; IsSemiring; IsSemiringWithoutAnnihilatingZero;
  IsCommutativeMonoid; IsMonoid; IsSemigroup; IsMagma)
open import Relation.Binary.Structures using (IsEquivalence)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts; restricts-refl; restricts-trans)
open import Arithmetic.TensorKronLaws R
open import Arithmetic.TensorDirectLaws R
open import Arithmetic.TensorDistributivity R using (distribute; factor)
open import Arithmetic.LegZip

-- A placed tensor: n leg dimensions and a tensor of that shape.
record PTensor : Set c where
  constructor _,ᵖ_
  field
    shape  : Vec ℕ n
    tensor : Tensor (toList shape)
open PTensor public

infix 4 _≳_ _≃_
_≳_ : PTensor → PTensor → Set (c ⊔ ℓ)
X ≳ Y = Restricts (tensor X) (tensor Y)

record _≃_ (X Y : PTensor) : Set (c ⊔ ℓ) where
  constructor equiv
  field
    forth : X ≳ Y
    back  : Y ≳ X
open _≃_ public

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : PTensor → PTensor → PTensor
(v ,ᵖ X) ⊕ (w ,ᵖ Y) = Sh+ v w ,ᵖ D v w X Y
(v ,ᵖ X) ⊗ (w ,ᵖ Y) = Sh× v w ,ᵖ K v w X Y

𝟘 𝟙 : PTensor
𝟘 = replicate n 0 ,ᵖ 𝟎 n
𝟙 = replicate n 1 ,ᵖ 𝟏 n

private
  ≃-refl : ∀ {X} → X ≃ X
  ≃-refl {X} = equiv (restricts-refl (tensor X)) (restricts-refl (tensor X))

  ≃-sym : ∀ {X Y} → X ≃ Y → Y ≃ X
  ≃-sym e = equiv (back e) (forth e)

  ≃-trans : ∀ {X Y Z} → X ≃ Y → Y ≃ Z → X ≃ Z
  ≃-trans e f = equiv (restricts-trans (forth e) (forth f)) (restricts-trans (back f) (back e))

  ⊕-cong : ∀ {X X′ Y Y′} → X ≃ X′ → Y ≃ Y′ → (X ⊕ Y) ≃ (X′ ⊕ Y′)
  ⊕-cong e f = equiv (restricts-D (forth e) (forth f)) (restricts-D (back e) (back f))

  ⊗-cong : ∀ {X X′ Y Y′} → X ≃ X′ → Y ≃ Y′ → (X ⊗ Y) ≃ (X′ ⊗ Y′)
  ⊗-cong e f = equiv (restricts-K (forth e) (forth f)) (restricts-K (back e) (back f))

  ⊕-assoc : ∀ X Y Z → ((X ⊕ Y) ⊕ Z) ≃ (X ⊕ (Y ⊕ Z))
  ⊕-assoc (u ,ᵖ X) (v ,ᵖ Y) (w ,ᵖ Z) = equiv (restricts-D-assoc u v w X Y Z) (restricts-D-assoc′ u v w X Y Z)

  ⊕-comm : ∀ X Y → (X ⊕ Y) ≃ (Y ⊕ X)
  ⊕-comm (v ,ᵖ X) (w ,ᵖ Y) = equiv (restricts-D-comm v w X Y) (restricts-D-comm w v Y X)

  ⊕-identityʳ : ∀ X → (X ⊕ 𝟘) ≃ X
  ⊕-identityʳ (v ,ᵖ X) = equiv (restricts-D-zero v X) (restricts-D-zero′ v X)

  ⊕-identityˡ : ∀ X → (𝟘 ⊕ X) ≃ X
  ⊕-identityˡ X = ≃-trans (⊕-comm 𝟘 X) (⊕-identityʳ X)

  ⊗-assoc : ∀ X Y Z → ((X ⊗ Y) ⊗ Z) ≃ (X ⊗ (Y ⊗ Z))
  ⊗-assoc (u ,ᵖ X) (v ,ᵖ Y) (w ,ᵖ Z) = equiv (restricts-K-assoc u v w X Y Z) (restricts-K-assoc′ u v w X Y Z)

  ⊗-comm : ∀ X Y → (X ⊗ Y) ≃ (Y ⊗ X)
  ⊗-comm (v ,ᵖ X) (w ,ᵖ Y) = equiv (restricts-K-comm v w X Y) (restricts-K-comm w v Y X)

  ⊗-identityʳ : ∀ X → (X ⊗ 𝟙) ≃ X
  ⊗-identityʳ (v ,ᵖ X) = equiv (restricts-K-unit v X) (restricts-K-unit′ v X)

  ⊗-identityˡ : ∀ X → (𝟙 ⊗ X) ≃ X
  ⊗-identityˡ X = ≃-trans (⊗-comm 𝟙 X) (⊗-identityʳ X)

  -- X ⊗ (Y ⊕ Z) ≃ X⊗Y ⊕ X⊗Z, from Arithmetic.TensorDistributivity on the canonical zips.
  distribˡ : ∀ X Y Z → (X ⊗ (Y ⊕ Z)) ≃ ((X ⊗ Y) ⊕ (X ⊗ Z))
  distribˡ (u ,ᵖ X) (v ,ᵖ Y) (w ,ᵖ Z) = equiv
    (distribute (zipV _+ₙ_ v w) (zipV _×ₙ_ u (Sh+ v w)) (zipV _×ₙ_ u v) (zipV _×ₙ_ u w) (zipV _+ₙ_ (Sh× u v) (Sh× u w)) X Y Z)
    (factor (zipV _+ₙ_ v w) (zipV _×ₙ_ u (Sh+ v w)) (zipV _×ₙ_ u v) (zipV _×ₙ_ u w) (zipV _+ₙ_ (Sh× u v) (Sh× u w)) X Y Z)

  zeroˡ : ∀ X → (𝟘 ⊗ X) ≃ 𝟘
  zeroˡ (w ,ᵖ Y) = equiv (restricts-zero (λ i → R.zeroˡ _) (λ _ → R.refl)) (restricts-zero (λ _ → R.refl) (λ j → R.zeroˡ _))
    where module R = CommutativeSemiring R

-- The commutative semiring of placed tensors modulo restriction-equivalence.
tensorSemiring : CommutativeSemiring c (c ⊔ ℓ)
tensorSemiring = record
  { Carrier = PTensor
  ; _≈_ = _≃_
  ; _+_ = _⊕_
  ; _*_ = _⊗_
  ; 0# = 𝟘
  ; 1# = 𝟙
  ; isCommutativeSemiring = record
    { isSemiring = record
      { isSemiringWithoutAnnihilatingZero = record
        { +-isCommutativeMonoid = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = record { refl = ≃-refl; sym = ≃-sym; trans = ≃-trans } ; ∙-cong = ⊕-cong }
              ; assoc = ⊕-assoc }
            ; identity = ⊕-identityˡ , ⊕-identityʳ }
          ; comm = ⊕-comm }
        ; *-cong = ⊗-cong
        ; *-assoc = ⊗-assoc
        ; *-identity = ⊗-identityˡ , ⊗-identityʳ
        ; distrib = distribˡ , (λ X Y Z → ≃-trans (⊗-comm (Y ⊕ Z) X) (≃-trans (distribˡ X Y Z) (⊕-cong (⊗-comm X Y) (⊗-comm X Z)))) }
      ; zero = zeroˡ , (λ X → ≃-trans (⊗-comm X 𝟘) (zeroˡ X)) }
    ; *-comm = ⊗-comm } }
