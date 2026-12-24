{-# OPTIONS --safe --without-K #-}
-- W₂(ℤ), the p-typical Witt vectors of length two over ℤ, as a commutative ring.
-- Packages the laws of `Arithmetic.WittLength2Ring` (Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §5)
-- into the standard-library `CommutativeRing`, with propositional equality as the equivalence.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2RingBundle (n : ℕ) (prime : Prime (suc n)) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing; IsRing; IsAbelianGroup; IsGroup; IsMonoid; IsMagma; IsSemigroup)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; isEquivalence)
open import Arithmetic.WittLength2Ring n prime

⊗-zeroʳ : ∀ a → a ⊗ 𝟘 ≡ 𝟘
⊗-zeroʳ a = trans (⊗-comm a 𝟘) (⊗-zeroˡ a)

W₂-isCommutativeRing : IsCommutativeRing _≡_ _⊕_ _⊗_ neg 𝟘 𝟙
W₂-isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _⊕_ } ; assoc = ⊕-assoc }
          ; identity = ⊕-identityˡ , ⊕-identityʳ }
        ; inverse = ⊕-inverseˡ , ⊕-inverseʳ
        ; ⁻¹-cong = cong neg }
      ; comm = ⊕-comm }
    ; *-cong = cong₂ _⊗_
    ; *-assoc = ⊗-assoc
    ; *-identity = ⊗-identityˡ , ⊗-identityʳ
    ; distrib = ⊗-distribˡ-⊕ , (λ a b c → ⊗-distribʳ-⊕ a b c)
    }
  ; *-comm = ⊗-comm
  }

W₂-CommutativeRing : CommutativeRing _ _
W₂-CommutativeRing = record { isCommutativeRing = W₂-isCommutativeRing }
