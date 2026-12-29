{-# OPTIONS --safe --without-K #-}
-- Finite-budget form of the vertex-reduction hypothesis and the arithmetic of its two diagonal calls.
--
-- gln `ReducesVertices g t₀ t` is `∀ V → Reduces g t₀ t V`: one reduction statement for every vertex
-- budget V.  The diagonal argument (`PlaneNet.not_forall_reducesVertices`) instantiates it at two
-- budgets only, and one round (`eventually_reducesVertices_mul`) answers a budget V from the
-- predecessor at g·V.  This module records both facts for an abstract predicate `R g₀ t₀ t V`:
--
--   * `Chain.iterate`   : l rounds answer budget V from the l budgets V, gV, …, g^(l-1)V;
--   * `GrowthExponent`  : the bounds σ s = 2^(80·e(s)·l), e(s) = (2·2^s)^s, satisfy σ 0 = (16^l)^20
--                         and σ 1100 ≤ 2^(16^l) for l ≥ 80·e(1100) + 16;
--   * `widths-fit`      : t₁ = z(16z), t₂ = z(16 t₁) give t₂⁴ ≤ z²⁰ when z ≥ 16;
--   * `short≤long`      : the second budget does not exceed the first.
--
-- Sources: gln GaussianModel/AbcAndZeta/NonTreeFunctional/Diagonalization/DiagonalArgument.lean
-- (`exists_not_reducesVertices`, `not_forall_reducesVertices`) and VertexReduction/Main.lean
-- (`eventually_reducesVertices_mul`).  Only the arithmetic and the budget bookkeeping are checked here;
-- the surface evaluators, the circle contradiction and the models are not formalised.
module Arithmetic.VertexReductionBudgets where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
open import Data.Nat.Properties as N
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; subst₂)
open +-*-Solver using (solve; _:*_; _:+_; _:=_; _:^_; con)

------------------------------------------------------------------------
-- Budget-indexed iteration of one reduction round

module Chain (R : ℕ → ℕ → ℕ → ℕ → Set) (g t : ℕ) where

  -- One round at budget V: the predecessor is queried at g·V only.
  Round : ℕ → Set
  Round V = ∀ {g₀ t′} → t ≤ t′ → R g₀ t t′ (g * V) → R (g₀ * g) t (16 * t′) V

  -- The budgets V, gV, …, g^(l-1)V at which l rounds are needed.
  Rounds : ℕ → ℕ → Set
  Rounds zero    V = ⊤
  Rounds (suc l) V = Round V × Rounds l (g * V)

  private
    16^-step : ∀ l t → 16 ^ (suc l) * t ≡ 16 * (16 ^ l * t)
    16^-step l t = N.*-assoc 16 (16 ^ l) t

    le : ∀ l → t ≤ 16 ^ l * t
    le l = N.m≤n*m t (16 ^ l) {{N.m^n≢0 16 l}}

  iterate : (∀ V → R 1 t t V) → ∀ l V → Rounds l V → R (g ^ l) t (16 ^ l * t) V
  iterate base zero    V tt = subst (λ x → R 1 t x V) (sym (N.*-identityˡ t)) (base V)
  iterate base (suc l) V (round , rest) =
    subst₂ (λ y x → R y t x V) (N.*-comm (g ^ l) g) (sym (16^-step l t))
      (round (le l) (iterate base l (g * V) rest))

------------------------------------------------------------------------
-- Growth exponents of the diagonal scale

-- e(s) = (2·2^s)^s and σ_l(s) = 2^(80·e(s)·l); the scale of `exists_not_reducesVertices`.
e : ℕ → ℕ
e s = (2 * 2 ^ s) ^ s

σ : ℕ → ℕ → ℕ
σ l s = 2 ^ (80 * e s * l)

n<2^n : ∀ n → n < 2 ^ n
n<2^n zero    = s≤s z≤n
n<2^n (suc n) =
  N.≤-trans (s≤s (n<2^n n))
    (N.≤-trans (N.+-monoˡ-≤ (2 ^ n) (N.m^n>0 2 n))
      (N.≤-reflexive (solve 1 (λ x → x :+ x := con 2 :* x) refl (2 ^ n))))

n≤4^n : ∀ n → n ≤ 4 ^ n
n≤4^n n = N.≤-trans (N.<⇒≤ (n<2^n n)) (N.^-monoˡ-≤ n (s≤s (s≤s z≤n)))

-- σ_l(0) = (16^l)^20, so z²⁰ ≤ σ_l(0) for z = 16^l.
σ-bottom : ∀ l → σ l 0 ≡ (16 ^ l) ^ 20
σ-bottom l =
  trans (cong (2 ^_) (solve 1 (λ x → con 80 :* con 1 :* x := con 4 :* x :* con 20) refl l))
    (sym (trans (cong (_^ 20) (N.^-*-assoc 2 4 l)) (N.^-*-assoc 2 (4 * l) 20)))

-- σ_l(s) ≤ 2^(16^l) once l ≥ 80·e(s) + 16: the exponent b·l is at most 4^l · 4^l = 16^l.
σ-top : ∀ s l → 80 * e s + 16 ≤ l → σ l s ≤ 2 ^ (16 ^ l)
σ-top s l b≤l = N.^-monoʳ-≤ 2 (N.≤-trans (N.*-mono-≤ b≤l′ (n≤4^n l))
    (N.≤-reflexive (sym (N.^-distribʳ-* l 4 4))))
  where
  b≤l′ : 80 * e s ≤ 4 ^ l
  b≤l′ = N.≤-trans (N.m≤m+n _ 16) (N.≤-trans b≤l (n≤4^n l))

------------------------------------------------------------------------
-- Widths and budgets of the two calls

t₁ t₂ k : ℕ → ℕ
t₁ z = z * (16 * z)
t₂ z = z * (16 * t₁ z)
k z = t₂ z ^ 4

-- With z ≥ 16: k ≤ z²⁰ ≤ σ 0, as needed for `hk` in the diagonal.
widths-fit : ∀ z → 16 ≤ z → k z ≤ z ^ 20
widths-fit z 16≤z =
  N.≤-trans (N.^-monoˡ-≤ 4 t₂≤z⁵) (N.≤-reflexive (N.^-*-assoc z 5 4))
  where
  z*z : 256 ≤ z * z
  z*z = N.*-mono-≤ 16≤z 16≤z
  eq₂ : t₂ z ≡ z * z * z * 256
  eq₂ = solve 1 (λ x → x :* (con 16 :* (x :* (con 16 :* x))) := x :* x :* x :* con 256) refl z
  eq₅ : z ^ 5 ≡ z * z * z * (z * z)
  eq₅ = solve 1 (λ x → x :^ 5 := x :* x :* x :* (x :* x)) refl z
  t₂≤z⁵ : t₂ z ≤ z ^ 5
  t₂≤z⁵ = subst₂ _≤_ (sym eq₂) (sym eq₅) (N.*-monoʳ-≤ (z * z * z) z*z)

-- The vertex budget queried at width b·ρ words: 2^k · 13ρ · (b·ρ).
budget : ℕ → ℕ → ℕ → ℕ
budget kk ρ b = 2 ^ kk * (13 * ρ * (b * ρ))

-- budget is monotone in the word count b; with short = σ 52 and long = σ 52 · σ 44 this orders
-- the two diagonal budgets V₂ ≤ V₁.
budget-mono : ∀ kk ρ {a b} → a ≤ b → budget kk ρ a ≤ budget kk ρ b
budget-mono kk ρ a≤b = N.*-monoʳ-≤ (2 ^ kk) (N.*-monoʳ-≤ (13 * ρ) (N.*-monoˡ-≤ ρ a≤b))

short≤long : ∀ short m → 1 ≤ m → short ≤ short * m
short≤long short m 1≤m = N.m≤m*n short m {{>-nonZero 1≤m}}

V₂≤V₁ : ∀ kk ρ short m → 1 ≤ m → budget kk ρ short ≤ budget kk ρ (short * m)
V₂≤V₁ kk ρ short m 1≤m = budget-mono kk ρ (short≤long short m 1≤m)
