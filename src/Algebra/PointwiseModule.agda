{-# OPTIONS --safe --without-K #-}

-- The R-module of functions A → R with pointwise operations.
--
-- For a commutative ring R and any type A, the functions A → R form an
-- R-module: x + y, c·x, 0 and −x act at each point, and two functions are
-- equal when they agree at every point.  The standard library has the
-- direct product of two modules and the tensor unit but no function-space
-- module.  Pointwise equality means that no function extensionality is used.
--
-- The case A = Word a d (words of length d over an alphabet of size a) is
-- the space of coordinate tensors used for the Specht module over ℚ.

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (Module)

module Algebra.PointwiseModule {r ℓr} (R : CommutativeRing r ℓr) {a} (A : Set a) where

open import Level using (_⊔_)
open import Algebra.Module.Structures.Biased using (IsModuleFromLeft)
open import Algebra.Module.Structures using (IsLeftModule; IsLeftSemimodule; IsPreleftSemimodule)
open import Algebra.Structures using (IsCommutativeMonoid; IsMonoid; IsSemigroup; IsMagma)
open import Algebra.Definitions using (Inverse)
open import Data.Product.Base using (_,_)
open import Relation.Binary using (IsEquivalence)
open CommutativeRing R renaming (Carrier to S)

Fn : Set (a ⊔ r)
Fn = A → S

infix 4 _≈ᶠ_
_≈ᶠ_ : Fn → Fn → Set (a ⊔ ℓr)
x ≈ᶠ y = ∀ i → x i ≈ y i

private
  _+ᶠ_ : Fn → Fn → Fn
  (x +ᶠ y) i = x i + y i

  0ᶠ : Fn
  0ᶠ _ = 0#

  -ᶠ_ : Fn → Fn
  (-ᶠ x) i = - x i

  _*ᶠ_ : S → Fn → Fn
  (c *ᶠ x) i = c * x i

  isEq : IsEquivalence _≈ᶠ_
  isEq = record
    { refl = λ _ → refl
    ; sym = λ e i → sym (e i)
    ; trans = λ e f i → trans (e i) (f i)
    }

  isMonoidᶠ : IsCommutativeMonoid _≈ᶠ_ _+ᶠ_ 0ᶠ
  isMonoidᶠ = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEq ; ∙-cong = λ e f i → +-cong (e i) (f i) }
        ; assoc = λ x y z i → +-assoc (x i) (y i) (z i)
        }
      ; identity = (λ x i → +-identityˡ (x i)) , (λ x i → +-identityʳ (x i))
      }
    ; comm = λ x y i → +-comm (x i) (y i)
    }

  preleft : IsPreleftSemimodule semiring _≈ᶠ_ _+ᶠ_ 0ᶠ _*ᶠ_
  preleft = record
    { *ₗ-cong = λ e f i → *-cong (e) (f i)
    ; *ₗ-zeroˡ = λ x i → zeroˡ (x i)
    ; *ₗ-distribʳ = λ x c d i → distribʳ (x i) c d
    ; *ₗ-identityˡ = λ x i → *-identityˡ (x i)
    ; *ₗ-assoc = λ c d x i → *-assoc c d (x i)
    ; *ₗ-zeroʳ = λ c i → zeroʳ c
    ; *ₗ-distribˡ = λ c x y i → distribˡ c (x i) (y i)
    }

  isLeft : IsLeftModule ring _≈ᶠ_ _+ᶠ_ 0ᶠ -ᶠ_ _*ᶠ_
  isLeft = record
    { isLeftSemimodule = record { +ᴹ-isCommutativeMonoid = isMonoidᶠ ; isPreleftSemimodule = preleft }
    ; -ᴹ‿cong = λ e i → -‿cong (e i)
    ; -ᴹ‿inverse = (λ x i → -‿inverseˡ (x i)) , (λ x i → -‿inverseʳ (x i))
    }

-- The pointwise module.
pointwise : Module R (a ⊔ r) (a ⊔ ℓr)
pointwise = record
  { Carrierᴹ = Fn
  ; _≈ᴹ_ = _≈ᶠ_
  ; _+ᴹ_ = _+ᶠ_
  ; _*ₗ_ = _*ᶠ_
  ; _*ᵣ_ = λ x c i → c * x i
  ; 0ᴹ = 0ᶠ
  ; -ᴹ_ = -ᶠ_
  ; isModule = IsModuleFromLeft.isModule (record { isLeftModule = isLeft })
  }
