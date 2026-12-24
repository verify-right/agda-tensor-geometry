{-# OPTIONS --safe --without-K #-}
-- Signed fibre squares: integer matrices bounded in absolute value by a fibre square over ℕ.
--
-- For F : Y → ℤ split F = F⁺ − F⁻ with F⁺ = `pos ∘ F`, F⁻ = `neg ∘ F` : Y → ℕ (`pos-⊖-neg`, `pos+neg`: F⁺ + F⁻ = |F|).
-- The signed fibre sum above v is `sfiber g v F = fiber g v F⁺ ⊖ fiber g v F⁻`, the difference of the ℕ-fibre sums of
-- `Finite.FiberSquare`. Then
--   * `sfiber-bound`:   |sfiber g v F| ≤ fiber g v |F|           (triangle inequality: cancellation only helps);
--   * `SquareZ f g M N`: |Σ_{g y = v} M x y| ≤ N (f x) v for an integer matrix M and a natural matrix N;
--   * `square-abs`:     an ℕ-square `Square f g |M| N` gives `SquareZ f g M N`;
--   * `vertical-signed`: `Square f₁ g₁ |M| N` and `Square f₂ g₂ N N′` give `SquareZ (f₂ ∘ f₁) (g₂ ∘ g₁) M N′`.
-- The converse of `square-abs` fails: for M = (1, −1) merged to one point, |Σ| = 0 while fiber |M| = 2.
-- Reference: the triangle inequality for finite sums; Mac Lane, Categories for the Working Mathematician, §IX.6.
module Finite.FiberSquareSigned where

open import Finite.FiberSquare
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
import Data.Integer.Properties as ℤP
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; ∣_∣; _⊖_)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong; sym; trans; subst)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (sum; sum-cong-≋; ∑-distrib-+)

-- Positive and negative parts.
pos neg : ℤ → ℕ
pos (+ n) = n
pos -[1+ n ] = 0
neg (+ n) = 0
neg -[1+ n ] = suc n

pos-⊖-neg : ∀ z → pos z ⊖ neg z ≡ z
pos-⊖-neg (+ n) = refl
pos-⊖-neg -[1+ n ] = refl

pos+neg : ∀ z → pos z + neg z ≡ ∣ z ∣
pos+neg (+ n) = NP.+-identityʳ n
pos+neg -[1+ n ] = refl

∣⊖∣≤+ : ∀ m n → ∣ m ⊖ n ∣ ≤ m + n
∣⊖∣≤+ m n with m NP.≤? n
... | yes le = NP.≤-trans (NP.≤-reflexive (ℤP.∣⊖∣-≤ le)) (NP.≤-trans (NP.m∸n≤m n m) (NP.m≤n+m n m))
... | no ¬le = NP.≤-trans
  (NP.≤-reflexive (trans (ℤP.∣m⊖n∣≡∣n⊖m∣ m n) (ℤP.∣⊖∣-≤ (NP.<⇒≤ (NP.≰⇒> ¬le)))))
  (NP.≤-trans (NP.m∸n≤m m n) (NP.m≤m+n m n))

-- Signed fibre sum.
sfiber : ∀ {m n} → (Fin m → Fin n) → Fin n → (Fin m → ℤ) → ℤ
sfiber g v F = fiber g v (pos ∘ F) ⊖ fiber g v (neg ∘ F)

fiber-+ : ∀ {m n} (g : Fin m → Fin n) (v : Fin n) (F G : Fin m → ℕ) →
  fiber g v (λ y → F y + G y) ≡ fiber g v F + fiber g v G
fiber-+ {m} g v F G = trans (sum-cong-≋ {m} (λ y → NP.*-distribˡ-+ (ind (g y) v) (F y) (G y)))
  (∑-distrib-+ (λ y → ind (g y) v * F y) (λ y → ind (g y) v * G y))

fiber-cong : ∀ {m n} (g : Fin m → Fin n) (v : Fin n) {F G : Fin m → ℕ} → (∀ y → F y ≡ G y) → fiber g v F ≡ fiber g v G
fiber-cong {m} g v h = sum-cong-≋ {m} (λ y → cong (λ k → ind (g y) v * k) (h y))

sfiber-bound : ∀ {m n} (g : Fin m → Fin n) (v : Fin n) (F : Fin m → ℤ) → ∣ sfiber g v F ∣ ≤ fiber g v (∣_∣ ∘ F)
sfiber-bound g v F = NP.≤-trans (∣⊖∣≤+ (fiber g v (pos ∘ F)) (fiber g v (neg ∘ F))) (NP.≤-reflexive eq)
  where
  eq : fiber g v (pos ∘ F) + fiber g v (neg ∘ F) ≡ fiber g v (∣_∣ ∘ F)
  eq = trans (sym (fiber-+ g v (pos ∘ F) (neg ∘ F))) (fiber-cong g v (λ y → pos+neg (F y)))

------------------------------------------------------------------------
-- Squares

ZMatrix : ℕ → ℕ → Set
ZMatrix m n = Fin m → Fin n → ℤ

absM : ∀ {m n} → ZMatrix m n → Matrix m n
absM M x y = ∣ M x y ∣

SquareZ : ∀ {a b c d} → (Fin a → Fin c) → (Fin b → Fin d) → ZMatrix a b → Matrix c d → Set
SquareZ f g M N = ∀ x v → ∣ sfiber g v (M x) ∣ ≤ N (f x) v

square-abs : ∀ {a b c d} {f : Fin a → Fin c} {g : Fin b → Fin d} {M : ZMatrix a b} {N : Matrix c d} →
  Square f g (absM M) N → SquareZ f g M N
square-abs {g = g} {M = M} s x v = NP.≤-trans (sfiber-bound g v (M x)) (s x v)

vertical-signed : ∀ {a b c d e f} {f₁ : Fin a → Fin c} {f₂ : Fin c → Fin e} {g₁ : Fin b → Fin d} {g₂ : Fin d → Fin f}
  {M : ZMatrix a b} {N : Matrix c d} {N′ : Matrix e f} →
  Square f₁ g₁ (absM M) N → Square f₂ g₂ N N′ → SquareZ (f₂ ∘ f₁) (g₂ ∘ g₁) M N′
vertical-signed {f₁ = f₁} {f₂ = f₂} {g₁ = g₁} {g₂ = g₂} {M = M} {N = N} {N′ = N′} s t =
  square-abs {f = f₂ ∘ f₁} {g = g₂ ∘ g₁} {M = M} {N = N′}
    (vertical {f₁ = f₁} {f₂ = f₂} {g₁ = g₁} {g₂ = g₂} {M = absM M} {N = N} {N′ = N′} s t)
