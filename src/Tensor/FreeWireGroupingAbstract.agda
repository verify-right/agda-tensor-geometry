{-# OPTIONS --safe --without-K #-}
-- Abstract forms of Lemmas 3.7 and 3.8 (free-wire grouping) over a restriction spectrum.
--
-- Data: a restriction algebra A, a preorder ≲′ on "grouped" objects, a grouping map γ : A → B
-- and an embedding φ : B → A (in the source, φ(U) = U ⊗ e₁ and γ groups legs k−1, k).
-- Hypothesis (sandwich): for each T there are m, m′ with
--     T ≲ φ(γ T) ⊠ ⟨m+1⟩     and     φ(γ T) ≲ T ⊠ ⟨m′+1⟩.
-- Conclusion for a spectrum F with F⟨2⟩ = 1 (so F⟨m⟩ = 1 by Lemma 3.6):
--   F T = F (φ (γ T)),   and γ S ∼ γ T ⇒ F S = F T   (Lemma 3.7),
--   F∘φ is a spectrum on the grouped objects, and F = (F∘φ)∘γ     (Lemma 3.8).
-- The concrete sandwiches for leg grouping are not proved here.
-- Source: Chen–Yuan, arXiv:2411.15789v2, Lemmas 3.6–3.8 (numbering as in the project review).
module Tensor.FreeWireGroupingAbstract where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Tensor.RestrictionSpectrum

module Grouping (A : RestrictionAlgebra) (M : OrderedMonoid)
  (S : Spectrum A M) where
  open RestrictionAlgebra A
  open OrderedMonoid M
  open Spectrum S

  -- A free unit: F⟨m+1⟩ = 1 for all m; follows from F⟨2⟩ = 1 by Lemma 3.6.
  free-unit : F ⟨ 2 ⟩ ≡ 𝟏 → ∀ n → F ⟨ suc n ⟩ ≡ 𝟏
  free-unit = lemma-3-6

  -- Multiplying by a free unit does not change F.
  F-absorb : (∀ n → F ⟨ suc n ⟩ ≡ 𝟏) → ∀ x n → F (x ⊠ ⟨ suc n ⟩) ≡ F x
  F-absorb u x n = trans (F-mul x _) (trans (cong (F x ·_) (u n)) (identityʳ _))

  record Sandwich {B : Set} (φ : B → Tensor) (γ : Tensor → B) : Set where
    field
      up   : ∀ T → Σ ℕ (λ m → T ≲ (φ (γ T) ⊠ ⟨ suc m ⟩))
      down : ∀ T → Σ ℕ (λ m → φ (γ T) ≲ (T ⊠ ⟨ suc m ⟩))

  module _ {B : Set} {φ : B → Tensor} {γ : Tensor → B} (sw : Sandwich φ γ)
           (u : ∀ n → F ⟨ suc n ⟩ ≡ 𝟏) where
    open Sandwich sw

    -- F T = F (φ (γ T)): the core of Lemma 3.7.
    F-sandwich : ∀ T → F T ≡ F (φ (γ T))
    F-sandwich T with up T | down T
    ... | m , p | m′ , q =
      ≤-antisym (≤-trans (F-mono p) (≤-reflexive (F-absorb u _ m)))
                (≤-trans (F-mono q) (≤-reflexive (F-absorb u T m′)))
      where ≤-reflexive : ∀ {x y} → x ≡ y → x ≤ᵥ y
            ≤-reflexive refl = ≤-refl

    -- Lemma 3.7: γ S ∼ γ T ⇒ F S = F T, for a preorder ≲′ on B along which φ is monotone.
    lemma-3-7 : (_≲′_ : B → B → Set) → (∀ {a b} → a ≲′ b → φ a ≲ φ b) →
      ∀ S T → γ S ≲′ γ T → γ T ≲′ γ S → F S ≡ F T
    lemma-3-7 _≲′_ φ-mono S T st ts =
      trans (F-sandwich S) (trans (F-cong (φ-mono st) (φ-mono ts)) (sym (F-sandwich T)))

    -- Lemma 3.8: F∘φ is a spectrum on a restriction algebra B′ whenever φ is a
    -- structure-preserving map (monotone, multiplicative and unit-preserving up to equivalence);
    -- and F = (F∘φ)∘γ.
    module Transport (A′ : RestrictionAlgebra) where
      open RestrictionAlgebra A′ renaming (Tensor to Tensor′; _≲_ to _≲′_; _⊠_ to _⊠′_; ⟨_⟩ to ⟨_⟩′)
      module _ (φ′ : Tensor′ → Tensor)
        (φ-mono : ∀ {a b} → a ≲′ b → φ′ a ≲ φ′ b)
        (φ-⊠  : ∀ a b → φ′ (a ⊠′ b) ≲ (φ′ a ⊠ φ′ b))
        (φ-⊠⁻ : ∀ a b → (φ′ a ⊠ φ′ b) ≲ φ′ (a ⊠′ b))
        (φ-1  : φ′ ⟨ 1 ⟩′ ≲ ⟨ 1 ⟩) (φ-1⁻ : ⟨ 1 ⟩ ≲ φ′ ⟨ 1 ⟩′) where

        pullback : Spectrum A′ M
        pullback = record
          { F = λ a → F (φ′ a)
          ; F-mono = λ h → F-mono (φ-mono h)
          ; F-mul = λ a b → trans (F-cong (φ-⊠ a b) (φ-⊠⁻ a b)) (F-mul (φ′ a) (φ′ b))
          ; F-one = trans (F-cong φ-1 φ-1⁻) F-one
          }
