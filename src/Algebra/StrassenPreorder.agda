{-# OPTIONS --safe --without-K #-}
-- Strassen preorders on commutative semirings (Strassen 1988, "The asymptotic spectrum of
-- tensors", §2; Lean counterpart: PaperLib/Algebra/Order/StrassenPreorder.lean, constructive
-- fragment without spectral existence).  A Strassen preorder is a semiring preorder that
-- reflects the order of ℕ and bounds every element by a natural number.
module Algebra.StrassenPreorder where

open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (Level; _⊔_; suc)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsPreorder; IsEquivalence)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R using (Carrier; _≈_; _+_; _*_; 0#; 1#)

  -- ℕ-cast and powers, defined by the semiring operations.
  natCast : ℕ → Carrier
  natCast zero = 0#
  natCast (suc n) = 1# + natCast n

  pow : Carrier → ℕ → Carrier
  pow x zero = 1#
  pow x (suc n) = x * pow x n

  record IsStrassenPreorder {ℓ′} (_≲_ : Rel Carrier ℓ′) : Set (c ⊔ ℓ ⊔ ℓ′) where
    field
      isPreorder : IsPreorder _≈_ _≲_
      natCast-reflects : ∀ {n m} → natCast n ≲ natCast m → n ℕ.≤ m
      natCast-monotone : ∀ {n m} → n ℕ.≤ m → natCast n ≲ natCast m
      add-mono : ∀ {a b a′ b′} → a ≲ b → a′ ≲ b′ → (a + a′) ≲ (b + b′)
      mul-mono : ∀ {a b a′ b′} → a ≲ b → a′ ≲ b′ → (a * a′) ≲ (b * b′)
      bounded : ∀ a → ∃ λ n → a ≲ natCast n
    open IsPreorder isPreorder public using () renaming (refl to ≲-refl; trans to ≲-trans; reflexive to ≲-reflexive)

    -- Restriction equivalence a ∼ b ⇔ a ≲ b ∧ b ≲ a.
    _∼_ : Rel Carrier ℓ′
    a ∼ b = (a ≲ b) × (b ≲ a)

    ∼-refl : ∀ {a} → a ∼ a
    ∼-refl = ≲-refl , ≲-refl

    ∼-sym : ∀ {a b} → a ∼ b → b ∼ a
    ∼-sym (p , q) = q , p

    ∼-trans : ∀ {a b d} → a ∼ b → b ∼ d → a ∼ d
    ∼-trans (p , q) (p′ , q′) = ≲-trans p p′ , ≲-trans q′ q

    ∼-isEquivalence : IsEquivalence _∼_
    ∼-isEquivalence = record { refl = ∼-refl ; sym = ∼-sym ; trans = ∼-trans }

    ∼-add : ∀ {a b a′ b′} → a ∼ b → a′ ∼ b′ → (a + a′) ∼ (b + b′)
    ∼-add (p , q) (p′ , q′) = add-mono p p′ , add-mono q q′

    ∼-mul : ∀ {a b a′ b′} → a ∼ b → a′ ∼ b′ → (a * a′) ∼ (b * b′)
    ∼-mul (p , q) (p′ , q′) = mul-mono p p′ , mul-mono q q′

    pow-mono : ∀ {a b} n → a ≲ b → pow a n ≲ pow b n
    pow-mono zero _ = ≲-refl
    pow-mono (suc n) p = mul-mono p (pow-mono n p)

    natCast-iff : ∀ {n m} → natCast n ≲ natCast m → n ℕ.≤ m
    natCast-iff = natCast-reflects

    -- Scaling by naturals is monotone in both arguments.
    natCast-mul-mono : ∀ {n m a b} → n ℕ.≤ m → a ≲ b → (natCast n * a) ≲ (natCast m * b)
    natCast-mul-mono n≤m p = mul-mono (natCast-monotone n≤m) p

-- Monotone semiring homomorphisms between preordered semirings.
module _ {c ℓ c′ ℓ′ ℓ₁ ℓ₂} (R : CommutativeSemiring c ℓ) (S : CommutativeSemiring c′ ℓ′)
         (let module R = CommutativeSemiring R) (let module S = CommutativeSemiring S)
         (_≲R_ : Rel R.Carrier ℓ₁) (_≲S_ : Rel S.Carrier ℓ₂) where
  record MonotoneHom : Set (c ⊔ ℓ ⊔ c′ ⊔ ℓ′ ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      φ : R.Carrier → S.Carrier
      φ-0 : φ R.0# S.≈ S.0#
      φ-1 : φ R.1# S.≈ S.1#
      φ-+ : ∀ a b → φ (a R.+ b) S.≈ (φ a S.+ φ b)
      φ-* : ∀ a b → φ (a R.* b) S.≈ (φ a S.* φ b)
      monotone : ∀ {a b} → a ≲R b → φ a ≲S φ b
