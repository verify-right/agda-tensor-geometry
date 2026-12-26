{-# OPTIONS --safe --without-K #-}
-- Squared norms of seminormal vectors from swap ratios, and the determinant of a rank-2 Gram matrix.
--
-- Setting.  Let s_τ be the monic Gram–Schmidt vectors indexed by the standard tableaux τ of one shape, and let
-- R(τ) be the product of the explicit factors Δ/(Δ−1), (Δ+1)/Δ of `Arithmetic.ContentSwapRatio`.  The aim is
-- ‖s_τ‖² = R(τ) for all τ, and then  det G = ∏_τ ‖s_τ‖²  for the Gram matrix G of the unreduced vectors v_τ, because the
-- change of basis v ↦ s is unitriangular (determinant 1) and the s_τ are orthogonal.
--
-- Named hypothesis (outstanding obligation S8c/S8d, not proved here).  `SwapFormula` states, for every legal swap
-- τ ~ σ, that the true squared norms have the same ratio as R:  ‖s_σ‖²·R(τ) = ‖s_τ‖²·R(σ).  This is the cross-multiplied form
-- of the Young swap formula  ‖s_σ‖²/‖s_τ‖² = 1 − 1/Δ²  and is where Jucys–Murphy diagonality and the normalization of
-- the off-diagonal coefficient enter (Okounkov–Vershik, Selecta Math. 2 (1996); Ryom-Hansen, arXiv:0904.4243 §2).
-- The record also asks for a pointwise inverse of R, i.e. that no factor vanishes (|Δ| ≥ 2 for legal swaps).
--
-- Proved here:
--  * `norm≡R-along`: SwapFormula + ‖s_{τ₀}‖² = R(τ₀) ⇒ ‖s_τ‖² = R(τ) for every τ joined to τ₀ by swaps;
--  * `norm≡R`: the same for all standard tableaux of one shape, using `Arithmetic.SYTConnect.connected`;
--  * `cross-from-ratio`: the cross-multiplied formula follows from  ‖s_σ‖² = ρ‖s_τ‖²  and  R(σ) = ρ R(τ);
--  * `gram2-det`: for Gram matrix [[a,b],[b,d]], s₂ = v₂, s₁ = v₁ − κv₂ with κd = b: det G = ‖s₁‖²·‖s₂‖².
-- Not covered: the determinant of a Gram matrix of arbitrary size (needs determinants of unitriangular products); only
-- the 2×2 case is proved.  `SeminormalExample` evaluates the shape (2,2).

module Arithmetic.SeminormalDet where

open import Arithmetic.SYTConnect using (Swap; Connected; connected)
open import Arithmetic.YoungDiagram using (SYT; Partition)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Construct.Closure.Equivalence using (EqClosure)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.Construct.Closure.Symmetric using (SymClosure; fwd; bwd)
open import Relation.Binary.PropositionalEquality

private
  swap-assoc : ∀ p r r′ → p * (r′ * r) ≡ (p * r) * r′
  swap-assoc = solve-∀

  swap-assoc′ : ∀ s r r′ → (s * r) * r′ ≡ s * (r′ * r)
  swap-assoc′ = solve-∀

  *-id : ∀ p → p * 1ℚ ≡ p
  *-id = solve-∀

  *-comm′ : ∀ p q → p * q ≡ q * p
  *-comm′ = solve-∀

-- Cancellation of a factor with a given inverse.
cancel : ∀ p s r r′ → r′ * r ≡ 1ℚ → p * r ≡ s * r → p ≡ s
cancel p s r r′ h e = begin
  p                  ≡⟨ sym (*-id p) ⟩
  p * 1ℚ             ≡⟨ cong (p *_) (sym h) ⟩
  p * (r′ * r)       ≡⟨ swap-assoc p r r′ ⟩
  (p * r) * r′       ≡⟨ cong (_* r′) e ⟩
  (s * r) * r′       ≡⟨ swap-assoc′ s r r′ ⟩
  s * (r′ * r)       ≡⟨ cong (s *_) h ⟩
  s * 1ℚ             ≡⟨ *-id s ⟩
  s                  ∎
  where open ≡-Reasoning

-- The Young swap formula, as a named hypothesis on a relation `_~_` of legal swaps.
record SwapFormula {X : Set} (_~_ : X → X → Set) (norm R : X → ℚ) : Set where
  field
    R⁻¹   : X → ℚ
    R⁻¹-R : ∀ x → R⁻¹ x * R x ≡ 1ℚ
    cross : ∀ {x y} → x ~ y → norm y * R x ≡ norm x * R y

module _ {X : Set} {_~_ : X → X → Set} {norm R : X → ℚ} (F : SwapFormula _~_ norm R) where
  open SwapFormula F

  private
    forward : ∀ {x y} → x ~ y → norm x ≡ R x → norm y ≡ R y
    forward {x} {y} s h = cancel (norm y) (R y) (R x) (R⁻¹ x) (R⁻¹-R x)
      (trans (cross s) (trans (cong (_* R y) h) (*-comm′ (R x) (R y))))

    backward : ∀ {x y} → x ~ y → norm y ≡ R y → norm x ≡ R x
    backward {x} {y} s h = cancel (norm x) (R x) (R y) (R⁻¹ y) (R⁻¹-R y)
      (trans (sym (cross s)) (trans (cong (_* R x) h) (*-comm′ (R y) (R x))))

  -- ‖s_τ‖² = R(τ) propagates along chains of swaps in either direction.
  norm≡R-along : ∀ {x y} → EqClosure _~_ x y → norm x ≡ R x → norm y ≡ R y
  norm≡R-along ε                  h = h
  norm≡R-along (fwd s ◅ rest)     h = norm≡R-along rest (forward s h)
  norm≡R-along (bwd s ◅ rest)     h = norm≡R-along rest (backward s h)

-- All standard tableaux of a shape.
norm≡R : ∀ {n a} {ν : Partition a} {norm R : SYT n ν → ℚ} → SwapFormula Swap norm R →
  ∀ (t₀ : SYT n ν) → norm t₀ ≡ R t₀ → ∀ t → norm t ≡ R t
norm≡R {n = n} {ν = ν} F t₀ h t = norm≡R-along F (connected n ν t₀ t) h

-- The swap formula in ratio form implies the cross-multiplied form.
cross-from-ratio : ∀ (ρ nτ nσ Rτ Rσ : ℚ) → nσ ≡ ρ * nτ → Rσ ≡ ρ * Rτ → nσ * Rτ ≡ nτ * Rσ
cross-from-ratio ρ nτ nσ Rτ Rσ hn hR = begin
  nσ * Rτ         ≡⟨ cong (_* Rτ) hn ⟩
  (ρ * nτ) * Rτ   ≡⟨ rearrange ρ nτ Rτ ⟩
  nτ * (ρ * Rτ)   ≡⟨ cong (nτ *_) (sym hR) ⟩
  nτ * Rσ         ∎
  where
    open ≡-Reasoning
    rearrange : ∀ ρ n R → (ρ * n) * R ≡ n * (ρ * R)
    rearrange = solve-∀

------------------------------------------------------------------------
-- Rank 2: determinant of a Gram matrix

-- ‖v₁ − κ v₂‖² for the Gram matrix [[a,b],[b,d]].
norm² : ℚ → ℚ → ℚ → ℚ → ℚ
norm² a b d κ = a - (1ℚ + 1ℚ) * κ * b + κ * κ * d

-- With κ d = b (Gram–Schmidt), the vectors s₁ = v₁ − κ v₂ and s₂ = v₂ are orthogonal and det G = ‖s₁‖²‖s₂‖².
gram2-det : ∀ a b d κ → κ * d ≡ b → a * d - b * b ≡ norm² a b d κ * d
gram2-det a b d κ h = begin
  a * d - b * b                              ≡⟨ expand₁ a b d ⟩
  a * d - (1ℚ + 1ℚ) * b * b + b * b          ≡⟨ cong (λ x → a * d - (1ℚ + 1ℚ) * b * x + x * x) (sym h) ⟩
  a * d - (1ℚ + 1ℚ) * b * (κ * d) + (κ * d) * (κ * d)
                                             ≡⟨ expand₂ a b d κ ⟩
  norm² a b d κ * d                          ∎
  where
    open ≡-Reasoning
    expand₁ : ∀ a b d → a * d - b * b ≡ a * d - (1ℚ + 1ℚ) * b * b + b * b
    expand₁ = solve-∀
    expand₂ : ∀ a b d κ → a * d - (1ℚ + 1ℚ) * b * (κ * d) + (κ * d) * (κ * d) ≡ (a - (1ℚ + 1ℚ) * κ * b + κ * κ * d) * d
    expand₂ = solve-∀
