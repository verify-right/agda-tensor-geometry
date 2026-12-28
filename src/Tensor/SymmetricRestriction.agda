{-# OPTIONS --safe --without-K #-}
-- A restriction algebra whose product is symmetric monoidal up to restriction, and the rearrangements
-- this gives: associativity in the other direction, the unit on the left, interchange, powers of products.
--
-- `Tensor.RestrictionSpectrum.RestrictionAlgebra` fixes only that ⊠ is monotone.  The Kronecker product of
-- tensors is associative, commutative and unital up to permutation of legs, which are restrictions in both
-- directions.  Here one direction of each law is assumed; the others are derived.
-- Results: `⊠-assoc⁻`, `⊠-unitˡ`, `⊠-unitˡ⁻`, `interchange`, `⊗^-add`, `⊗^-add⁻`, `⊗^-⊠` ((a ⊠ b) ⊗^ n ≲ a ⊗^ n ⊠ b ⊗^ n),
-- `⊗^-mono`, `⊗^-mul`, `⊗^-mul⁻` (a ⊗^ (p·q) ≃ (a ⊗^ p) ⊗^ q).
-- Reference: Mac Lane, Categories for the Working Mathematician, §VII.1 (coherence for symmetric monoidal categories).
module Tensor.SymmetricRestriction where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; OrderedMonoid)

record SymmetricMonoidal (A : RestrictionAlgebra) : Set where
  open RestrictionAlgebra A
  field
    ⊠-comm   : ∀ a b → (a ⊠ b) ≲ (b ⊠ a)
    ⊠-assoc  : ∀ a b c → ((a ⊠ b) ⊠ c) ≲ (a ⊠ (b ⊠ c))
    ⊠-unitʳ  : ∀ a → (a ⊠ ⟨ 1 ⟩) ≲ a
    ⊠-unitʳ⁻ : ∀ a → a ≲ (a ⊠ ⟨ 1 ⟩)

-- The product of values is commutative and associative.
record CommutativeValues (M : OrderedMonoid) : Set where
  open OrderedMonoid M
  field
    ·-assoc : ∀ x y z → (x · y) · z ≡ x · (y · z)
    ·-comm  : ∀ x y → x · y ≡ y · x

module Laws (A : RestrictionAlgebra) (S : SymmetricMonoidal A) where
  open RestrictionAlgebra A
  open SymmetricMonoidal S

  infixr 2 _≲⟨_⟩_
  _≲⟨_⟩_ : ∀ x {y z} → x ≲ y → y ≲ z → x ≲ z
  _ ≲⟨ p ⟩ q = ≲-trans p q
  _∎ : ∀ x → x ≲ x
  _ ∎ = ≲-refl
  infix 3 _∎

  ⊠-assoc⁻ : ∀ a b c → (a ⊠ (b ⊠ c)) ≲ ((a ⊠ b) ⊠ c)
  ⊠-assoc⁻ a b c =
    a ⊠ (b ⊠ c) ≲⟨ ⊠-comm _ _ ⟩
    (b ⊠ c) ⊠ a ≲⟨ ⊠-mono (⊠-comm _ _) ≲-refl ⟩
    (c ⊠ b) ⊠ a ≲⟨ ⊠-assoc _ _ _ ⟩
    c ⊠ (b ⊠ a) ≲⟨ ⊠-mono ≲-refl (⊠-comm _ _) ⟩
    c ⊠ (a ⊠ b) ≲⟨ ⊠-comm _ _ ⟩
    (a ⊠ b) ⊠ c ∎

  ⊠-unitˡ : ∀ a → (⟨ 1 ⟩ ⊠ a) ≲ a
  ⊠-unitˡ a = ≲-trans (⊠-comm _ _) (⊠-unitʳ a)

  ⊠-unitˡ⁻ : ∀ a → a ≲ (⟨ 1 ⟩ ⊠ a)
  ⊠-unitˡ⁻ a = ≲-trans (⊠-unitʳ⁻ a) (⊠-comm _ _)

  interchange : ∀ a b c d → ((a ⊠ b) ⊠ (c ⊠ d)) ≲ ((a ⊠ c) ⊠ (b ⊠ d))
  interchange a b c d =
    (a ⊠ b) ⊠ (c ⊠ d) ≲⟨ ⊠-assoc _ _ _ ⟩
    a ⊠ (b ⊠ (c ⊠ d)) ≲⟨ ⊠-mono ≲-refl (⊠-assoc⁻ _ _ _) ⟩
    a ⊠ ((b ⊠ c) ⊠ d) ≲⟨ ⊠-mono ≲-refl (⊠-mono (⊠-comm _ _) ≲-refl) ⟩
    a ⊠ ((c ⊠ b) ⊠ d) ≲⟨ ⊠-mono ≲-refl (⊠-assoc _ _ _) ⟩
    a ⊠ (c ⊠ (b ⊠ d)) ≲⟨ ⊠-assoc⁻ _ _ _ ⟩
    (a ⊠ c) ⊠ (b ⊠ d) ∎

  -- Powers.
  ⊗^-mono : ∀ {a b} n → a ≲ b → (a ⊗^ n) ≲ (b ⊗^ n)
  ⊗^-mono zero h = ≲-refl
  ⊗^-mono (suc n) h = ⊠-mono h (⊗^-mono n h)

  ⊗^-add : ∀ a i j → (a ⊗^ (i + j)) ≲ ((a ⊗^ i) ⊠ (a ⊗^ j))
  ⊗^-add a zero j = ⊠-unitˡ⁻ _
  ⊗^-add a (suc i) j = ≲-trans (⊠-mono ≲-refl (⊗^-add a i j)) (⊠-assoc⁻ _ _ _)

  ⊗^-add⁻ : ∀ a i j → ((a ⊗^ i) ⊠ (a ⊗^ j)) ≲ (a ⊗^ (i + j))
  ⊗^-add⁻ a zero j = ⊠-unitˡ _
  ⊗^-add⁻ a (suc i) j = ≲-trans (⊠-assoc _ _ _) (⊠-mono ≲-refl (⊗^-add⁻ a i j))

  ⊗^-⊠ : ∀ a b n → ((a ⊠ b) ⊗^ n) ≲ ((a ⊗^ n) ⊠ (b ⊗^ n))
  ⊗^-⊠ a b zero = ⊠-unitʳ⁻ _
  ⊗^-⊠ a b (suc n) = ≲-trans (⊠-mono ≲-refl (⊗^-⊠ a b n)) (interchange _ _ _ _)

  ⊗^-⊠⁻ : ∀ a b n → ((a ⊗^ n) ⊠ (b ⊗^ n)) ≲ ((a ⊠ b) ⊗^ n)
  ⊗^-⊠⁻ a b zero = ⊠-unitʳ _
  ⊗^-⊠⁻ a b (suc n) = ≲-trans (interchange _ _ _ _) (⊠-mono ≲-refl (⊗^-⊠⁻ a b n))

  ⊗^-mul : ∀ a p q → (a ⊗^ (p * q)) ≲ ((a ⊗^ p) ⊗^ q)
  ⊗^-mul a p zero rewrite NP.*-zeroʳ p = ≲-refl
  ⊗^-mul a p (suc q) rewrite NP.*-suc p q = ≲-trans (⊗^-add a p (p * q)) (⊠-mono ≲-refl (⊗^-mul a p q))

  ⊗^-mul⁻ : ∀ a p q → ((a ⊗^ p) ⊗^ q) ≲ (a ⊗^ (p * q))
  ⊗^-mul⁻ a p zero rewrite NP.*-zeroʳ p = ≲-refl
  ⊗^-mul⁻ a p (suc q) rewrite NP.*-suc p q = ≲-trans (⊠-mono ≲-refl (⊗^-mul⁻ a p q)) (⊗^-add⁻ a p (p * q))
