{-# OPTIONS --safe --without-K #-}
-- A finite lift that preserves meets exactly and joins only approximately.
-- Source: subsets of {a, b} (exponent vectors with entries ≤ 1 over two coordinates).
-- Target: subsets of {a, b, c}. The lift adds c exactly when both a and b are present:
--     f (x₀, x₁) = (x₀, x₁, min x₀ x₁).
-- On the interval [0, (1,1)] with the sum valuation, v′ (f S) = v S + r S with r S = min x₀ x₁ ≤ 1,
-- so η = 1. The lift is monotone and preserves meets, but
--     f {a} ∨ f {b} = {a, b}  while  f ({a} ∨ {b}) = {a, b, c}:
-- the join defect is exactly 1 ≤ 2η.
module Lattice.ApproxLiftExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊓_; _⊔_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl)
open import Lattice.ExponentVectors 2 using () renaming (Exp to Exp₂; L to L₂; exponent-valuation to V₂)
open import Lattice.ExponentVectors 3 using () renaming (Exp to Exp₃; L to L₃; exponent-valuation to V₃)
import Lattice.ApproxLift L₂ L₃ as AL
open import Data.Nat.Solver using (module +-*-Solver)

bot top : Exp₂
bot _ = 0
top _ = 1

lift : Exp₂ → Exp₃
lift S fz = S fz
lift S (fs fz) = S (fs fz)
lift S (fs (fs fz)) = S fz ⊓ S (fs fz)

residual : Exp₂ → ℕ
residual S = S fz ⊓ S (fs fz)

lift-approx : AL.ApproxLift V₂ V₃ bot top lift residual 1
lift-approx = record
  { mono = λ h → λ { fz → h fz ; (fs fz) → h (fs fz) ; (fs (fs fz)) → ⊓-mono-≤ (h fz) (h (fs fz)) }
  ; meet = λ _ _ → λ { fz → refl ; (fs fz) → refl ; (fs (fs fz)) → min-swap _ _ _ _ }
  ; length = λ {S} _ → len (S fz) (S (fs fz)) (S fz ⊓ S (fs fz))
  ; bound = λ {S} (_ , up) → ≤-trans (m⊓n≤m (S fz) (S (fs fz))) (up fz)
  }
  where
  len : ∀ x y m → ((x + (y + (m + 0))) + 0) ≡ (x + (y + 0)) + m
  len = +-*-Solver.solve 3 (λ x y m → ((x :+ (y :+ (m :+ con 0))) :+ con 0) := (x :+ (y :+ con 0)) :+ m) refl
    where open +-*-Solver
  min-swap : ∀ a b c d → (a ⊓ c) ⊓ (b ⊓ d) ≡ (a ⊓ b) ⊓ (c ⊓ d)
  min-swap a b c d = begin
    (a ⊓ c) ⊓ (b ⊓ d) ≡⟨ ⊓-assoc a c (b ⊓ d) ⟩
    a ⊓ (c ⊓ (b ⊓ d)) ≡⟨ P.cong (a ⊓_) (P.sym (⊓-assoc c b d)) ⟩
    a ⊓ ((c ⊓ b) ⊓ d) ≡⟨ P.cong (λ z → a ⊓ (z ⊓ d)) (⊓-comm c b) ⟩
    a ⊓ ((b ⊓ c) ⊓ d) ≡⟨ P.cong (a ⊓_) (⊓-assoc b c d) ⟩
    a ⊓ (b ⊓ (c ⊓ d)) ≡⟨ P.sym (⊓-assoc a b (c ⊓ d)) ⟩
    (a ⊓ b) ⊓ (c ⊓ d) ∎
    where open P.≡-Reasoning

------------------------------------------------------------------------
-- The join defect: {a} ∨ {b} lifts to {a,b,c}, but f {a} ∨ f {b} = {a,b}.

import Lattice.Valued L₃ as V3

setA setB : Exp₂
setA fz = 1
setA (fs fz) = 0
setB fz = 0
setB (fs fz) = 1

join-of-lifts : V3.Valuation.val V₃ (λ i → lift setA i ⊔ lift setB i) ≡ 2
join-of-lifts = refl

lift-of-join : V3.Valuation.val V₃ (lift (λ i → setA i ⊔ setB i)) ≡ 3
lift-of-join = refl
