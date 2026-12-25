{-# OPTIONS --safe --without-K #-}
-- Cleared binary squeeze: 2^a ≤ q^m < 2^(a+1) gives ⟨2^a⟩ ≲ ⟨q⟩^{⊗m} ≲ ⟨2^(a+1)⟩ and
-- a·d ≤ m·F⟨q⟩ ≤ (a+1)·d for d = F⟨2⟩, with no logarithms and no Archimedean field.
--
-- The tensors are an abstract preordered type T with a unit ⟨n⟩ (diagonal tensor of size n) and a
-- product ⊗ (Kronecker product); the hypotheses are the diagonal restriction laws
--   m ≤ n ⇒ ⟨m⟩ ≲ ⟨n⟩,        ⟨m⟩ ⊗ ⟨n⟩ ≈ ⟨m·n⟩,        ⊗ monotone.
-- A price F is a monotone map into a preordered monoid with F(x ⊗ y) ≈ F x + F y and F⟨1⟩ ≈ 0.
-- Uniqueness of the price of ⟨q⟩ is the Archimedean comparison, taken as a hypothesis (`Arch`).
-- Reference: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988),
-- doi:10.1515/crll.1988.384.102 (normalisation of spectral points on diagonal tensors).
module Arithmetic.BinarySqueeze where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (yes; no)

------------------------------------------------------------------------
-- Binary floor logarithm, constructively

Floor : ℕ → ℕ → Set
Floor n a = 2 ^ a ≤ suc n × suc n < 2 ^ suc a

private
  double : ∀ x → suc x < 2 * suc x
  double x = subst (suc x <_) (*-comm (suc x) 2) (m<m*n (suc x) 2 (s≤s (s≤s z≤n)))

floor2 : ∀ n → Σ ℕ (Floor n)
floor2 zero = 0 , s≤s z≤n , s≤s (s≤s z≤n)
floor2 (suc n) with floor2 n
... | a , lo , hi with suc (suc n) <? 2 ^ suc a
...   | yes p = a , ≤-trans lo (n≤1+n _) , p
...   | no ¬p = suc a , ≤-reflexive e , subst (λ X → suc (suc n) < 2 * X) (sym e) (double (suc n))
  where e : 2 ^ suc a ≡ suc (suc n)
        e = ≤-antisym (≮⇒≥ ¬p) hi

-- The floor is unique.
floor-unique : ∀ {n a b} → Floor n a → Floor n b → a ≡ b
floor-unique {n} {a} {b} (l₁ , h₁) (l₂ , h₂) with <-cmp a b
... | tri< a<b _ _ = ⊥-elim (<-irrefl refl (<-≤-trans h₁ (≤-trans (^-monoʳ-≤ 2 a<b) l₂)))
... | tri≈ _ e _ = e
... | tri> _ _ b<a = ⊥-elim (<-irrefl refl (<-≤-trans h₂ (≤-trans (^-monoʳ-≤ 2 b<a) l₁)))

------------------------------------------------------------------------
-- Tensor level: diagonal restrictions ⟨2^a⟩ ≲ ⟨q⟩^{⊗m} ≲ ⟨2^(a+1)⟩

module Tensors
  {T : Set} (_≲_ : T → T → Set)
  (≲-refl : ∀ {x} → x ≲ x) (≲-trans : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z)
  (⟨_⟩ : ℕ → T) (_⊗_ : T → T → T)
  (unit-mono : ∀ {m n} → m ≤ n → ⟨ m ⟩ ≲ ⟨ n ⟩)
  (unit-mul : ∀ m n → (⟨ m ⟩ ⊗ ⟨ n ⟩) ≲ ⟨ m * n ⟩)
  (unit-mul⁻ : ∀ m n → ⟨ m * n ⟩ ≲ (⟨ m ⟩ ⊗ ⟨ n ⟩))
  (⊗-mono : ∀ {x x′ y y′} → x ≲ x′ → y ≲ y′ → (x ⊗ y) ≲ (x′ ⊗ y′))
  where

  -- Kronecker power; the zeroth power is the unit ⟨1⟩.
  _⊗^_ : T → ℕ → T
  x ⊗^ zero  = ⟨ 1 ⟩
  x ⊗^ suc m = x ⊗ (x ⊗^ m)

  power-unit : ∀ q m → (⟨ q ⟩ ⊗^ m) ≲ ⟨ q ^ m ⟩
  power-unit q zero    = ≲-refl
  power-unit q (suc m) = ≲-trans (⊗-mono ≲-refl (power-unit q m)) (unit-mul q (q ^ m))

  unit-power : ∀ q m → ⟨ q ^ m ⟩ ≲ (⟨ q ⟩ ⊗^ m)
  unit-power q zero    = ≲-refl
  unit-power q (suc m) = ≲-trans (unit-mul⁻ q (q ^ m)) (⊗-mono ≲-refl (unit-power q m))

  -- Cleared squeeze for any a with 2^a ≤ q^m < 2^(a+1).
  squeeze : ∀ q m a → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a →
    ⟨ 2 ^ a ⟩ ≲ (⟨ q ⟩ ⊗^ m) × (⟨ q ⟩ ⊗^ m) ≲ ⟨ 2 ^ suc a ⟩
  squeeze q m a lo hi = ≲-trans (unit-mono lo) (unit-power q m) , ≲-trans (power-unit q m) (unit-mono (<⇒≤ hi))

------------------------------------------------------------------------
-- Price level: a·d ≤ m·F⟨q⟩ ≤ (a+1)·d

module Prices
  {T : Set} (_≲_ : T → T → Set)
  (≲-refl : ∀ {x} → x ≲ x) (≲-trans : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z)
  (⟨_⟩ : ℕ → T) (_⊗_ : T → T → T)
  (unit-mono : ∀ {m n} → m ≤ n → ⟨ m ⟩ ≲ ⟨ n ⟩)
  (unit-mul : ∀ m n → (⟨ m ⟩ ⊗ ⟨ n ⟩) ≲ ⟨ m * n ⟩)
  (unit-mul⁻ : ∀ m n → ⟨ m * n ⟩ ≲ (⟨ m ⟩ ⊗ ⟨ n ⟩))
  {C : Set} (_≤c_ : C → C → Set)
  (≤c-refl : ∀ {x} → x ≤c x) (≤c-trans : ∀ {x y z} → x ≤c y → y ≤c z → x ≤c z)
  (0c : C) (_+c_ : C → C → C)
  (+-mono : ∀ {x x′ y y′} → x ≤c x′ → y ≤c y′ → (x +c y) ≤c (x′ +c y′))
  (F : T → C)
  (F-mono : ∀ {x y} → x ≲ y → F x ≤c F y)
  (F-mul : ∀ m n → F ⟨ m * n ⟩ ≤c (F ⟨ m ⟩ +c F ⟨ n ⟩))
  (F-mul⁻ : ∀ m n → (F ⟨ m ⟩ +c F ⟨ n ⟩) ≤c F ⟨ m * n ⟩)
  (F-one : F ⟨ 1 ⟩ ≤c 0c) (F-one⁻ : 0c ≤c F ⟨ 1 ⟩)
  where

  -- n-fold sum x + … + x.
  _•_ : ℕ → C → C
  zero  • x = 0c
  suc m • x = x +c (m • x)

  price-power : ∀ q m → F ⟨ q ^ m ⟩ ≤c (m • F ⟨ q ⟩) × (m • F ⟨ q ⟩) ≤c F ⟨ q ^ m ⟩
  price-power q zero    = F-one , F-one⁻
  price-power q (suc m) =
    ≤c-trans (F-mul q (q ^ m)) (+-mono ≤c-refl (proj₁ (price-power q m))) ,
    ≤c-trans (+-mono ≤c-refl (proj₂ (price-power q m))) (F-mul⁻ q (q ^ m))

  -- a·d ≤ m·F⟨q⟩ ≤ (a+1)·d with d = F⟨2⟩, for any a with 2^a ≤ q^m < 2^(a+1).
  price-squeeze : ∀ q m a → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a →
    (a • F ⟨ 2 ⟩) ≤c (m • F ⟨ q ⟩) × (m • F ⟨ q ⟩) ≤c (suc a • F ⟨ 2 ⟩)
  price-squeeze q m a lo hi =
    ≤c-trans (proj₂ (price-power 2 a)) (≤c-trans (F-mono (unit-mono lo)) (F-mono-pow m)) ,
    ≤c-trans (≤c-trans (F-mono-pow′ m) (F-mono (unit-mono (<⇒≤ hi)))) (proj₁ (price-power 2 (suc a)))
    where
    F-mono-pow : ∀ m → F ⟨ q ^ m ⟩ ≤c (m • F ⟨ q ⟩)
    F-mono-pow m = proj₁ (price-power q m)
    F-mono-pow′ : ∀ m → (m • F ⟨ q ⟩) ≤c F ⟨ q ^ m ⟩
    F-mono-pow′ m = proj₂ (price-power q m)

  -- Uniqueness by Archimedean comparison. `Arch` is a hypothesis. If G satisfies the same cleared
  -- bounds a·d ≤ m·G ≤ (a+1)·d as F⟨q⟩ whenever 2^a ≤ q^m < 2^(a+1), then F⟨q⟩ ≤ G and G ≤ F⟨q⟩.
  module Unique (q : ℕ) (G : C)
    (fl : ∀ m → Σ ℕ λ a → 2 ^ a ≤ q ^ m × q ^ m < 2 ^ suc a)
    (Glo : ∀ m a → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a → (a • F ⟨ 2 ⟩) ≤c (m • G))
    (Ghi : ∀ m a → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a → (m • G) ≤c (suc a • F ⟨ 2 ⟩))
    (Arch : ∀ x y → (∀ m → (m • x) ≤c (F ⟨ 2 ⟩ +c (m • y))) → x ≤c y)
    where

    price≤ : F ⟨ q ⟩ ≤c G
    price≤ = Arch _ _ λ m → case m (fl m)
      where
      case : ∀ m → (Σ ℕ λ a → 2 ^ a ≤ q ^ m × q ^ m < 2 ^ suc a) → _
      case m (a , lo , hi) = ≤c-trans (proj₂ (price-squeeze q m a lo hi)) (+-mono ≤c-refl (Glo m a lo hi))

    ≤price : G ≤c F ⟨ q ⟩
    ≤price = Arch _ _ λ m → case m (fl m)
      where
      case : ∀ m → (Σ ℕ λ a → 2 ^ a ≤ q ^ m × q ^ m < 2 ^ suc a) → _
      case m (a , lo , hi) = ≤c-trans (Ghi m a lo hi) (+-mono ≤c-refl (proj₁ (price-squeeze q m a lo hi)))
