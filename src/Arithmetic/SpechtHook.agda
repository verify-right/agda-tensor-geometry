{-# OPTIONS --safe --without-K #-}

-- The hook shape (2,1), the smallest non-rectangular case of S8c.
--
-- The Specht module S^(2,1) is the span of the polytabloids e_t in the
-- permutation module M^(2,1) = ℚ³ on the tabloids b₁, b₂, b₃ (b_i has i alone
-- in row 2; σ b_i = b_σ(i)).  For the standard tableaux
--   t₁ = [1 2 / 3]   e_{t₁} = b₃ − b₁   (column {1,3})
--   t₂ = [1 3 / 2]   e_{t₂} = b₂ − b₁   (column {1,2})
-- the Jucys–Murphy elements X₂ = (1 2), X₃ = (1 3) + (2 3) are triangular
-- modulo lower terms; the seminormal vectors
--   f₁ = e_{t₁} − ½ e_{t₂},   f₂ = e_{t₂}
-- are eigenvectors with eigenvalues the contents of 2 and 3 in t_i:
--   t₁ : (c(2), c(3)) = (+1, −1),   t₂ : (c(2), c(3)) = (−1, +1).
-- Reference: Okounkov–Vershik, Selecta Math. 2 (1996), Thm 5.1 / §6;
-- James, LNM 682, Thm 8.4 (polytabloid basis).

module Arithmetic.SpechtHook where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; 1ℚ; 0ℚ; ½)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product using (_×_; _,_)

-- ℚ³ with the permutation action of S₃ on coordinates.
record V : Set where
  constructor ⟨_,_,_⟩
  field x₁ x₂ x₃ : ℚ

open V

infixl 6 _⊕_ _⊖_
infixr 7 _·_

_⊕_ _⊖_ : V → V → V
⟨ a , b , c ⟩ ⊕ ⟨ a′ , b′ , c′ ⟩ = ⟨ a + a′ , b + b′ , c + c′ ⟩
⟨ a , b , c ⟩ ⊖ ⟨ a′ , b′ , c′ ⟩ = ⟨ a - a′ , b - b′ , c - c′ ⟩

_·_ : ℚ → V → V
k · ⟨ a , b , c ⟩ = ⟨ k * a , k * b , k * c ⟩

-- transpositions as coordinate permutations: (i j) b_i = b_j
s₁₂ s₁₃ s₂₃ : V → V
s₁₂ ⟨ a , b , c ⟩ = ⟨ b , a , c ⟩
s₁₃ ⟨ a , b , c ⟩ = ⟨ c , b , a ⟩
s₂₃ ⟨ a , b , c ⟩ = ⟨ a , c , b ⟩

X₂ X₃ : V → V
X₂ v = s₁₂ v
X₃ v = s₁₃ v ⊕ s₂₃ v

-- tabloid basis and standard polytabloids
b₁ b₂ b₃ : V
b₁ = ⟨ 1ℚ , 0ℚ , 0ℚ ⟩
b₂ = ⟨ 0ℚ , 1ℚ , 0ℚ ⟩
b₃ = ⟨ 0ℚ , 0ℚ , 1ℚ ⟩

e₁ e₂ : V
e₁ = b₃ ⊖ b₁
e₂ = b₂ ⊖ b₁

-- X₂ is triangular on polytabloids modulo the lower one
X₂-e₂ : X₂ e₂ ≡ (- 1ℚ) · e₂
X₂-e₂ = refl

X₂-e₁ : X₂ e₁ ≡ e₁ ⊖ e₂
X₂-e₁ = refl

-- seminormal vectors
f₁ f₂ : V
f₁ = e₁ ⊖ ½ · e₂
f₂ = e₂

-- contents of 2 and 3 in t₁ and t₂
X₂-f₁ : X₂ f₁ ≡ 1ℚ · f₁
X₂-f₁ = refl

X₃-f₁ : X₃ f₁ ≡ (- 1ℚ) · f₁
X₃-f₁ = refl

X₂-f₂ : X₂ f₂ ≡ (- 1ℚ) · f₂
X₂-f₂ = refl

X₃-f₂ : X₃ f₂ ≡ 1ℚ · f₂
X₃-f₂ = refl

-- Jucys–Murphy pairs (c(2), c(3)) separate the two tableaux.
f₁-spectrum : (X₂ f₁ ≡ 1ℚ · f₁) × (X₃ f₁ ≡ (- 1ℚ) · f₁)
f₁-spectrum = X₂-f₁ , X₃-f₁

f₂-spectrum : (X₂ f₂ ≡ (- 1ℚ) · f₂) × (X₃ f₂ ≡ 1ℚ · f₂)
f₂-spectrum = X₂-f₂ , X₃-f₂
