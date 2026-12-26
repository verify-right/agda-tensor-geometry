{-# OPTIONS --safe --without-K #-}
-- Restriction-monotone spectra: the interface for asymptotic-spectrum arguments.
--
-- A `RestrictionAlgebra` is a preordered type of tensors (restriction ≲) with a monotone product ⊠
-- and diagonal tensors ⟨n⟩ satisfying ⟨m⟩ ⊠ ⟨n⟩ ≈ ⟨m·n⟩ and m ≤ n ⇒ ⟨m⟩ ≲ ⟨n⟩.  These are the
-- hypotheses of `Arithmetic.BinarySqueeze.Tensors`, which it re-exports (powers ⊗^).
-- A `Spectrum` into an ordered monoid V is a restriction-monotone, ⊠-multiplicative F with F⟨1⟩ = 1.
-- Source: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988),
-- doi:10.1515/crll.1988.384.102.  The ordered monoid V is abstract; ℕ and ℝ≥0 are instances.
module Tensor.RestrictionSpectrum where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≤)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Arithmetic.BinarySqueeze as BS

record RestrictionAlgebra : Set₁ where
  field
    Tensor : Set
    _≲_    : Tensor → Tensor → Set
    ≲-refl : ∀ {x} → x ≲ x
    ≲-trans : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z
    ⟨_⟩    : ℕ → Tensor
    _⊠_    : Tensor → Tensor → Tensor
    unit-mono : ∀ {m n} → m ≤ n → ⟨ m ⟩ ≲ ⟨ n ⟩
    unit-mul  : ∀ m n → (⟨ m ⟩ ⊠ ⟨ n ⟩) ≲ ⟨ m * n ⟩
    unit-mul⁻ : ∀ m n → ⟨ m * n ⟩ ≲ (⟨ m ⟩ ⊠ ⟨ n ⟩)
    ⊠-mono : ∀ {x x′ y y′} → x ≲ x′ → y ≲ y′ → (x ⊠ y) ≲ (x′ ⊠ y′)
  open BS.Tensors _≲_ ≲-refl ≲-trans ⟨_⟩ _⊠_ unit-mono unit-mul unit-mul⁻ ⊠-mono public

record OrderedMonoid : Set₁ where
  infixl 7 _·_
  infix 4 _≤ᵥ_
  field
    V : Set
    _≤ᵥ_ : V → V → Set
    ≤-refl : ∀ {x} → x ≤ᵥ x
    ≤-trans : ∀ {x y z} → x ≤ᵥ y → y ≤ᵥ z → x ≤ᵥ z
    ≤-antisym : ∀ {x y} → x ≤ᵥ y → y ≤ᵥ x → x ≡ y
    𝟏 : V
    _·_ : V → V → V
    identityˡ : ∀ x → 𝟏 · x ≡ x
    identityʳ : ∀ x → x · 𝟏 ≡ x
    ·-mono : ∀ {x x′ y y′} → x ≤ᵥ x′ → y ≤ᵥ y′ → x · y ≤ᵥ x′ · y′
  infixr 8 _^ᵥ_
  _^ᵥ_ : V → ℕ → V
  x ^ᵥ zero = 𝟏
  x ^ᵥ suc m = x · (x ^ᵥ m)

  ^ᵥ-mono : ∀ {x y} m → x ≤ᵥ y → x ^ᵥ m ≤ᵥ y ^ᵥ m
  ^ᵥ-mono zero h = ≤-refl
  ^ᵥ-mono (suc m) h = ·-mono h (^ᵥ-mono m h)

  𝟏-power : ∀ m → 𝟏 ^ᵥ m ≡ 𝟏
  𝟏-power zero = refl
  𝟏-power (suc m) = trans (identityˡ _) (𝟏-power m)

record Spectrum (A : RestrictionAlgebra) (M : OrderedMonoid) : Set where
  open RestrictionAlgebra A
  open OrderedMonoid M
  field
    F : Tensor → V
    F-mono : ∀ {x y} → x ≲ y → F x ≤ᵥ F y
    F-mul  : ∀ x y → F (x ⊠ y) ≡ F x · F y
    F-one  : F ⟨ 1 ⟩ ≡ 𝟏

  -- Equivalent tensors have equal values.
  F-cong : ∀ {x y} → x ≲ y → y ≲ x → F x ≡ F y
  F-cong p q = ≤-antisym (F-mono p) (F-mono q)

  F-⊗^ : ∀ x m → F (x ⊗^ m) ≡ F x ^ᵥ m
  F-⊗^ x zero = F-one
  F-⊗^ x (suc m) = trans (F-mul x (x ⊗^ m)) (cong (F x ·_) (F-⊗^ x m))

  F-unit-power : ∀ q m → F ⟨ q ^ m ⟩ ≡ F ⟨ q ⟩ ^ᵥ m
  F-unit-power q m = trans (F-cong (unit-power q m) (power-unit q m)) (F-⊗^ ⟨ q ⟩ m)

  private
    subst′ : ∀ {x y z} → x ≤ᵥ y → y ≡ z → x ≤ᵥ z
    subst′ p refl = p
    subst′₂ : ∀ {x y z} → x ≤ᵥ y → x ≡ z → z ≤ᵥ y
    subst′₂ p refl = p

  -- Lemma 3.6 (Chen–Yuan): F⟨2⟩ = 1 implies F⟨m⟩ = 1 for every m ≥ 1.
  lemma-3-6 : F ⟨ 2 ⟩ ≡ 𝟏 → ∀ n → F ⟨ suc n ⟩ ≡ 𝟏
  lemma-3-6 h2 n with BS.floor2 n
  ... | a , lo , hi = ≤-antisym up low
    where
      pw : F ⟨ 2 ^ suc a ⟩ ≡ 𝟏
      pw = trans (F-unit-power 2 (suc a)) (trans (cong (_^ᵥ suc a) h2) (𝟏-power (suc a)))
      up : F ⟨ suc n ⟩ ≤ᵥ 𝟏
      up = subst′ (F-mono (unit-mono (<⇒≤ hi))) pw
      low : 𝟏 ≤ᵥ F ⟨ suc n ⟩
      low = subst′₂ (F-mono (unit-mono (s≤s z≤n))) F-one

  -- Growth branch: θ ≤ F⟨2⟩ gives θ^a ≤ F⟨q⟩ whenever 2^a ≤ q.
  growth : ∀ {θ} → θ ≤ᵥ F ⟨ 2 ⟩ → ∀ {a q} → 2 ^ a ≤ q → θ ^ᵥ a ≤ᵥ F ⟨ q ⟩
  growth {θ} h {a} {q} le =
    ≤-trans (^ᵥ-mono a h)
      (≤-trans (≤-reflexive (sym (F-unit-power 2 a))) (F-mono (unit-mono le)))
    where ≤-reflexive : ∀ {x y} → x ≡ y → x ≤ᵥ y
          ≤-reflexive refl = ≤-refl
