{-# OPTIONS --safe --without-K #-}
-- Ring laws of W₂(ℤ), the p-typical Witt vectors of length two over ℤ.
--
-- The ghost map gh(x₀, x₁) = (x₀, x₀^p + p·x₁) is injective on ℤ × ℤ because ℤ has no p-torsion, and
-- `Arithmetic.WittLength2` shows that it turns ⊕ and ⊗ into componentwise addition and multiplication.
-- Each law of W₂(ℤ) therefore follows from the same law in ℤ × ℤ (Hazewinkel, Witt vectors. Part 1,
-- arXiv:0804.3888, §5: the ghost map is a ring homomorphism, injective over torsion-free rings).
-- Scope: the ring ℤ only; W₂ over other rings needs the polynomial identities themselves.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2Ring (n : ℕ) (prime : Prime (suc n)) where

open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_; _-_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Arithmetic.WittCarry using (_^_)
open import Arithmetic.WittLength2 n prime
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:*_; _:-_)

W₂ : Set
W₂ = ℤ × ℤ

_⊕_ _⊗_ : W₂ → W₂ → W₂
(x₀ , x₁) ⊕ (y₀ , y₁) = x₀ + y₀ , S₁ x₀ x₁ y₀ y₁
(x₀ , x₁) ⊗ (y₀ , y₁) = x₀ * y₀ , P₁ x₀ x₁ y₀ y₁

𝟘 𝟙 : W₂
𝟘 = + 0 , + 0
𝟙 = + 1 , + 0

gh : W₂ → ℤ
gh (x₀ , x₁) = ghost₁ x₀ x₁

gh-⊕ : ∀ a b → gh (a ⊕ b) ≡ gh a + gh b
gh-⊕ (x₀ , x₁) (y₀ , y₁) = ghost-sum x₀ x₁ y₀ y₁

gh-⊗ : ∀ a b → gh (a ⊗ b) ≡ gh a * gh b
gh-⊗ (x₀ , x₁) (y₀ , y₁) = ghost-prod x₀ x₁ y₀ y₁

addCancel : ∀ a b c → a + b ≡ a + c → b ≡ c
addCancel a b c e =
  trans (sym (trans (cong (λ t → t + b) (ZP.+-inverseˡ a)) (ZP.+-identityˡ b)))
  (trans (ZP.+-assoc (- a) a b)
  (trans (cong (λ t → (- a) + t) e)
  (trans (sym (ZP.+-assoc (- a) a c))
         (trans (cong (λ t → t + c) (ZP.+-inverseˡ a)) (ZP.+-identityˡ c)))))

-- Injectivity: (first component, ghost₁) determines a Witt vector.
ghost-inj : ∀ a b → proj₁ a ≡ proj₁ b → gh a ≡ gh b → a ≡ b
ghost-inj (x₀ , x₁) (y₀ , y₁) refl g = cong (x₀ ,_) (ZP.*-cancelˡ-≡ (+ p) x₁ y₁ (addCancel (x₀ ^ p) _ _ g))

private
  ext : ∀ {a b} → proj₁ a ≡ proj₁ b → gh a ≡ gh b → a ≡ b
  ext {a} {b} = ghost-inj a b

gh𝟘 : gh 𝟘 ≡ + 0
gh𝟘 = trans (cong₂ _+_ (ZP.*-zeroˡ ((+ 0) ^ n)) (ZP.*-zeroʳ (+ p))) (ZP.+-identityˡ (+ 0))

one^ : ∀ k → (+ 1) ^ k ≡ + 1
one^ ℕ.zero = refl
one^ (suc k) = trans (ZP.*-identityˡ ((+ 1) ^ k)) (one^ k)

gh𝟙 : gh 𝟙 ≡ + 1
gh𝟙 = trans (cong₂ _+_ (trans (ZP.*-identityˡ ((+ 1) ^ n)) (one^ n)) (ZP.*-zeroʳ (+ p))) refl

⊕-comm : ∀ a b → a ⊕ b ≡ b ⊕ a
⊕-comm a b = ext (ZP.+-comm (proj₁ a) (proj₁ b)) (trans (gh-⊕ a b) (trans (ZP.+-comm (gh a) (gh b)) (sym (gh-⊕ b a))))

⊕-assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
⊕-assoc a b c = ext (ZP.+-assoc (proj₁ a) (proj₁ b) (proj₁ c))
  (trans (gh-⊕ (a ⊕ b) c) (trans (cong (λ t → t + gh c) (gh-⊕ a b))
    (trans (ZP.+-assoc (gh a) (gh b) (gh c)) (trans (cong (λ t → gh a + t) (sym (gh-⊕ b c))) (sym (gh-⊕ a (b ⊕ c)))))))

⊕-identityˡ : ∀ a → 𝟘 ⊕ a ≡ a
⊕-identityˡ a = ext (ZP.+-identityˡ (proj₁ a)) (trans (gh-⊕ 𝟘 a) (trans (cong (λ t → t + gh a) gh𝟘) (ZP.+-identityˡ (gh a))))

⊕-identityʳ : ∀ a → a ⊕ 𝟘 ≡ a
⊕-identityʳ a = trans (⊕-comm a 𝟘) (⊕-identityˡ a)

⊗-comm : ∀ a b → a ⊗ b ≡ b ⊗ a
⊗-comm a b = ext (ZP.*-comm (proj₁ a) (proj₁ b)) (trans (gh-⊗ a b) (trans (ZP.*-comm (gh a) (gh b)) (sym (gh-⊗ b a))))

⊗-assoc : ∀ a b c → (a ⊗ b) ⊗ c ≡ a ⊗ (b ⊗ c)
⊗-assoc a b c = ext (ZP.*-assoc (proj₁ a) (proj₁ b) (proj₁ c))
  (trans (gh-⊗ (a ⊗ b) c) (trans (cong (λ t → t * gh c) (gh-⊗ a b))
    (trans (ZP.*-assoc (gh a) (gh b) (gh c)) (trans (cong (λ t → gh a * t) (sym (gh-⊗ b c))) (sym (gh-⊗ a (b ⊗ c)))))))

⊗-identityˡ : ∀ a → 𝟙 ⊗ a ≡ a
⊗-identityˡ a = ext (ZP.*-identityˡ (proj₁ a)) (trans (gh-⊗ 𝟙 a) (trans (cong (λ t → t * gh a) gh𝟙) (ZP.*-identityˡ (gh a))))

⊗-identityʳ : ∀ a → a ⊗ 𝟙 ≡ a
⊗-identityʳ a = trans (⊗-comm a 𝟙) (⊗-identityˡ a)

⊗-distribˡ-⊕ : ∀ a b c → a ⊗ (b ⊕ c) ≡ (a ⊗ b) ⊕ (a ⊗ c)
⊗-distribˡ-⊕ a b c = ext (ZP.*-distribˡ-+ (proj₁ a) (proj₁ b) (proj₁ c))
  (trans (gh-⊗ a (b ⊕ c)) (trans (cong (λ t → gh a * t) (gh-⊕ b c))
    (trans (ZP.*-distribˡ-+ (gh a) (gh b) (gh c))
      (trans (cong₂ _+_ (sym (gh-⊗ a b)) (sym (gh-⊗ a c))) (sym (gh-⊕ (a ⊗ b) (a ⊗ c)))))))

⊗-distribʳ-⊕ : ∀ a b c → (b ⊕ c) ⊗ a ≡ (b ⊗ a) ⊕ (c ⊗ a)
⊗-distribʳ-⊕ a b c = trans (⊗-comm (b ⊕ c) a) (trans (⊗-distribˡ-⊕ a b c) (cong₂ _⊕_ (⊗-comm a b) (⊗-comm a c)))

⊗-zeroˡ : ∀ a → 𝟘 ⊗ a ≡ 𝟘
⊗-zeroˡ a = ext (ZP.*-zeroˡ (proj₁ a)) (trans (gh-⊗ 𝟘 a) (trans (cong (λ t → t * gh a) gh𝟘) (trans (ZP.*-zeroˡ (gh a)) (sym gh𝟘))))

-- Additive inverse. Put N₁(x₀, x₁) = −x₁ − c(x₀, −x₀), where p·c(a, b) = a^p + b^p − (a+b)^p. Then
-- p·c(x₀, −x₀) = x₀^p + (−x₀)^p, so ghost₁(−x₀, N₁) = −ghost₁(x₀, x₁) for every prime p:
--   odd p:  (−x₀)^p = −x₀^p, so c(x₀, −x₀) = 0 and N₁ = −x₁;
--   p = 2:  (−x₀)² = x₀², so c(x₀, −x₀) = x₀² and N₁ = −x₁ − x₀² (the correction term).
-- The proof below is uniform in p and needs no parity case split.
N₁ : ℤ → ℤ → ℤ
N₁ x₀ x₁ = (- x₁) - WC.carry x₀ (- x₀)

neg : W₂ → W₂
neg (x₀ , x₁) = - x₀ , N₁ x₀ x₁

private
  zero^ : ∀ k → (+ 0) ^ suc k ≡ + 0
  zero^ k = refl

  ghost-neg-key : ∀ P a c A B → P * c ≡ (A + B) - (+ 0) → B + P * ((- a) - c) ≡ - (A + P * a)
  ghost-neg-key P a c A B h =
    trans (S.solve 4 (λ B P a c → B :+ P :* ((S.:- a) :- c) := (B :- P :* c) :+ S.:- (P :* a)) refl B P a c)
      (trans (cong (λ t → (B - t) + - (P * a)) h)
        (S.solve 3 (λ A B Pa → ((B :- ((A :+ B) :- S.con (+ 0))) :+ S.:- Pa) := S.:- (A :+ Pa)) refl A B (P * a)))

gh-neg : ∀ a → gh (neg a) ≡ - gh a
gh-neg (x₀ , x₁) = ghost-neg-key (+ p) x₁ (WC.carry x₀ (- x₀)) (x₀ ^ p) ((- x₀) ^ p)
  (trans (WC.carry-eq x₀ (- x₀)) (cong (λ t → (x₀ ^ p + (- x₀) ^ p) - t ^ p) (ZP.+-inverseʳ x₀)))

⊕-inverseʳ : ∀ a → a ⊕ neg a ≡ 𝟘
⊕-inverseʳ a = ext (ZP.+-inverseʳ (proj₁ a))
  (trans (gh-⊕ a (neg a)) (trans (cong (λ t → gh a + t) (gh-neg a)) (trans (ZP.+-inverseʳ (gh a)) (sym gh𝟘))))

⊕-inverseˡ : ∀ a → neg a ⊕ a ≡ 𝟘
⊕-inverseˡ a = trans (⊕-comm (neg a) a) (⊕-inverseʳ a)
