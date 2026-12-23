{-# OPTIONS --safe --without-K #-}
-- x₀x₁x₂ over F₂ = ℤ/2 as a one-term sum of products of cylinders (T = 3, one bit per block),
-- and a substitution that mixes blocks and leaves the cylinder class.
module Tensor.CylinderExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using ([]; _∷_; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥)
import Modular.Ring as M
open M 0 using (commutativeRing)
open import Tensor.Cylinder commutativeRing
open import Data.Nat.Base using (_*_; _+_)

bit : Bool → ℕ
bit false = 0
bit true = 1

X : Fin 3 → Set
X _ = Bool

-- f = x₀x₁x₂ = h₀·h₁·h₂ with h₀ = x₁, h₁ = x₂, h₂ = x₀: factor i ignores block i.
f : Pt X → ℕ
f x = bit (x fz) * (bit (x (fs fz)) * bit (x (fs (fs fz))))

term : Term X
term fz rest = bit (rest (fs fz) (λ ()))
term (fs fz) rest = bit (rest (fs (fs fz)) (λ ()))
term (fs (fs fz)) rest = bit (rest fz (λ ()))

cert : Cyl X f
cert = cyl (term ∷ []) (λ x → go (x fz) (x (fs fz)) (x (fs (fs fz))))
  where
  go : ∀ a b c → M._≈_ 0 (bit a * (bit b * bit c)) ((bit b * (bit c * (bit a * 1))) + 0)
  go false false false = refl
  go false false true = refl
  go false true false = refl
  go false true true = refl
  go true false false = refl
  go true false true = refl
  go true true false = refl
  go true true true = refl

-- One term.
_ : length (terms cert) ≡ 1
_ = refl

-- Mixing blocks: h(x₁) is a cylinder in block 0, but h(x₀ ⊕ x₁) is not: the points (0,0) and (1,0) agree off block 0.
h′ : Bool → Bool → ℕ
h′ a b = bit (a xor b)

_ : h′ false false ≡ 0
_ = refl
_ : h′ true false ≡ 1
_ = refl
