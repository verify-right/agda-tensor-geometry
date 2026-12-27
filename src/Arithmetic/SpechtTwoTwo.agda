{-# OPTIONS --safe --without-K #-}

-- The shape (2,2): S8c for a non-hook shape where straightening is needed.
--
-- M^(2,2) = ℚ⁶ has the tabloids {i j} = the 2-subset in row 2, in the order
-- 12, 13, 14, 23, 24, 34.  For a tableau [a b / c d] the polytabloid is
--   e = (1 − (a c))(1 − (b d)) {c d} = {c d} − {a d} − {c b} + {a b}.
-- Standard tableaux: t₁ = [1 2 / 3 4], t₂ = [1 3 / 2 4].
-- The non-standard tableau [1 2 / 4 3] satisfies the Garnir relation
--   e_[12/43] = e_t₁ − e_t₂.
-- X₂ e_t₁ is this non-standard polytabloid, so triangularity uses straightening.
-- Seminormal vectors f₁ = e_t₁ − ½ e_t₂, f₂ = e_t₂ have content triples
--   t₁ : (c(2),c(3),c(4)) = (+1,−1,0),   t₂ : (−1,+1,0).
-- Reference: James, LNM 682, Thm 8.4 and §7 (Garnir relations);
-- Okounkov–Vershik, Selecta Math. 2 (1996), Thm 5.1.

module Arithmetic.SpechtTwoTwo where

open import Data.Rational using (ℚ; _+_; _-_; _*_; -_; 1ℚ; 0ℚ; ½)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product using (_×_; _,_)

record V : Set where
  constructor ⟨_,_,_,_,_,_⟩
  field p q r s t u : ℚ

infixl 6 _⊕_ _⊖_
infixr 7 _·_

_⊕_ _⊖_ : V → V → V
⟨ a , b , c , d , e , f ⟩ ⊕ ⟨ a′ , b′ , c′ , d′ , e′ , f′ ⟩ =
  ⟨ a + a′ , b + b′ , c + c′ , d + d′ , e + e′ , f + f′ ⟩
⟨ a , b , c , d , e , f ⟩ ⊖ ⟨ a′ , b′ , c′ , d′ , e′ , f′ ⟩ =
  ⟨ a - a′ , b - b′ , c - c′ , d - d′ , e - e′ , f - f′ ⟩

_·_ : ℚ → V → V
k · ⟨ a , b , c , d , e , f ⟩ = ⟨ k * a , k * b , k * c , k * d , k * e , k * f ⟩

-- transposition (i j) acting on 2-subsets
s₁₂ s₁₃ s₂₃ s₁₄ s₂₄ s₃₄ : V → V
s₁₂ ⟨ p , q , r , s , t , u ⟩ = ⟨ p , s , t , q , r , u ⟩
s₁₃ ⟨ p , q , r , s , t , u ⟩ = ⟨ s , q , u , p , t , r ⟩
s₂₃ ⟨ p , q , r , s , t , u ⟩ = ⟨ q , p , r , s , u , t ⟩
s₁₄ ⟨ p , q , r , s , t , u ⟩ = ⟨ t , u , r , s , p , q ⟩
s₂₄ ⟨ p , q , r , s , t , u ⟩ = ⟨ r , q , p , u , t , s ⟩
s₃₄ ⟨ p , q , r , s , t , u ⟩ = ⟨ p , r , q , t , s , u ⟩

-- Jucys–Murphy elements
X₂ X₃ X₄ : V → V
X₂ v = s₁₂ v
X₃ v = s₁₃ v ⊕ s₂₃ v
X₄ v = (s₁₄ v ⊕ s₂₄ v) ⊕ s₃₄ v

-- tabloids {12},{13},{14},{23},{24},{34}
t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ : V
t₁₂ = ⟨ 1ℚ , 0ℚ , 0ℚ , 0ℚ , 0ℚ , 0ℚ ⟩
t₁₃ = ⟨ 0ℚ , 1ℚ , 0ℚ , 0ℚ , 0ℚ , 0ℚ ⟩
t₁₄ = ⟨ 0ℚ , 0ℚ , 1ℚ , 0ℚ , 0ℚ , 0ℚ ⟩
t₂₃ = ⟨ 0ℚ , 0ℚ , 0ℚ , 1ℚ , 0ℚ , 0ℚ ⟩
t₂₄ = ⟨ 0ℚ , 0ℚ , 0ℚ , 0ℚ , 1ℚ , 0ℚ ⟩
t₃₄ = ⟨ 0ℚ , 0ℚ , 0ℚ , 0ℚ , 0ℚ , 1ℚ ⟩

-- polytabloid of [a b / c d] from the tabloids {cd},{ad},{cb},{ab}
poly : V → V → V → V → V
poly cd ad cb ab = ((cd ⊖ ad) ⊖ cb) ⊕ ab

e₁ e₂ e₃ : V      -- [1 2/3 4], [1 3/2 4], non-standard [1 2/4 3]
e₁ = poly t₃₄ t₁₄ t₂₃ t₁₂
e₂ = poly t₂₄ t₁₄ t₂₃ t₁₃
e₃ = poly t₃₄ t₁₃ t₂₄ t₁₂

-- Garnir relation (straightening of the non-standard polytabloid)
garnir : e₃ ≡ e₁ ⊖ e₂
garnir = refl

-- Specht module is stable and X₂,X₃ triangular, X₄ = 0 (content 0)
X₂-e₁ : X₂ e₁ ≡ e₃
X₂-e₁ = refl

X₂-e₁-std : X₂ e₁ ≡ e₁ ⊖ e₂
X₂-e₁-std = refl

X₂-e₂ : X₂ e₂ ≡ (- 1ℚ) · e₂
X₂-e₂ = refl

X₃-e₁ : X₃ e₁ ≡ (- 1ℚ) · e₁ ⊕ e₂
X₃-e₁ = refl

X₃-e₂ : X₃ e₂ ≡ 1ℚ · e₂
X₃-e₂ = refl

X₄-e₁ : X₄ e₁ ≡ 0ℚ · e₁
X₄-e₁ = refl

X₄-e₂ : X₄ e₂ ≡ 0ℚ · e₂
X₄-e₂ = refl

-- seminormal vectors
f₁ f₂ : V
f₁ = e₁ ⊖ ½ · e₂
f₂ = e₂

f₁-spectrum : (X₂ f₁ ≡ 1ℚ · f₁) × (X₃ f₁ ≡ (- 1ℚ) · f₁) × (X₄ f₁ ≡ 0ℚ · f₁)
f₁-spectrum = refl , refl , refl

f₂-spectrum : (X₂ f₂ ≡ (- 1ℚ) · f₂) × (X₃ f₂ ≡ 1ℚ · f₂) × (X₄ f₂ ≡ 0ℚ · f₂)
f₂-spectrum = refl , refl , refl
