{-# OPTIONS --safe --without-K #-}
-- Cauchy–Schwarz for integer sums Σ_{i<n}, and its consequence for ratios d ≤ N·⟨u,δ⟩.
--
--   (Σ aᵢbᵢ)² ≤ (Σ aᵢ²)(Σ bᵢ²)                                    (`cauchy-schwarz`)
--   d = Σ uᵢ² ≤ N·Σ uᵢδᵢ  ⇒  d ≤ N²·Σ δᵢ²     (`ratio-bound`)
-- Proof of the first: induction on n; adding the term n changes AB − C² by
-- Σ_{i<n} (aᵢbₙ − aₙbᵢ)² ≥ 0 (a partial Lagrange identity). The second: d² ≤ N²C² ≤ N²·d·Σδ², then cancel d.
-- This is the ℕ-indexed counterpart of `Algebra.OrderedSums.cauchy-schwarz` (agda-linear-algebra),
-- which is stated for `Fin n` over an abstract ordered ring.
module Finite.CauchySchwarz where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; NonNegative; nonNegative; -[1+_]; +≤+) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; +-mono-≤; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-cancelʳ-≤-pos; i≤j⇒0≤j-i; 0≤i-j⇒j≤i; +-identityʳ)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Lattice.PolarizationZero using (sumZ-nonneg; square-nonneg)

private
  lag : ∀ n (a b : ℕ → ℤ) (a′ b′ : ℤ) →
        sumZ n (λ i → (a i * b′ - a′ * b i) * (a i * b′ - a′ * b i))
        ≡ sumZ n (λ i → a i * a i) * (b′ * b′) + (a′ * a′) * sumZ n (λ i → b i * b i)
          - (+ 2) * (a′ * b′) * sumZ n (λ i → a i * b i)
  lag zero a b a′ b′ = base a′ b′
    where base : ∀ x y → 0ℤ ≡ 0ℤ * (y * y) + (x * x) * 0ℤ - (+ 2) * (x * y) * 0ℤ
          base = solve-∀
  lag (suc n) a b a′ b′ = PE.trans (PE.cong (λ t → t + (a n * b′ - a′ * b n) * (a n * b′ - a′ * b n)) (lag n a b a′ b′))
    (step (sumZ n (λ i → a i * a i)) (sumZ n (λ i → b i * b i)) (sumZ n (λ i → a i * b i)) (a n) (b n) a′ b′)
    where step : ∀ A B C x y a′ b′ →
            (A * (b′ * b′) + (a′ * a′) * B - (+ 2) * (a′ * b′) * C) + (x * b′ - a′ * y) * (x * b′ - a′ * y)
            ≡ (A + x * x) * (b′ * b′) + (a′ * a′) * (B + y * y) - (+ 2) * (a′ * b′) * (C + x * y)
          step = solve-∀

cauchy-schwarz : ∀ n (a b : ℕ → ℤ) →
  (sumZ n (λ i → a i * b i)) * (sumZ n (λ i → a i * b i)) ≤ᶻ sumZ n (λ i → a i * a i) * sumZ n (λ i → b i * b i)
cauchy-schwarz zero a b = ≤-reflexive PE.refl
cauchy-schwarz (suc n) a b = ≤-trans (≤-reflexive (e₁ C (a n) (b n)))
  (≤-trans (+-mono-≤ (+-mono-≤ ih cross) (≤-reflexive PE.refl)) (≤-reflexive (e₂ A B (a n) (b n))))
  where
  A = sumZ n (λ i → a i * a i)
  B = sumZ n (λ i → b i * b i)
  C = sumZ n (λ i → a i * b i)
  ih = cauchy-schwarz n a b
  e₁ : ∀ C x y → (C + x * y) * (C + x * y) ≡ (C * C + (+ 2) * (x * y) * C) + (x * y) * (x * y)
  e₁ = solve-∀
  e₂ : ∀ A B x y → (A * B + (A * (y * y) + (x * x) * B)) + (x * y) * (x * y) ≡ (A + x * x) * (B + y * y)
  e₂ = solve-∀
  -- 2 aₙbₙ C ≤ A bₙ² + aₙ² B  (the partial Lagrange sum is nonnegative)
  cross : (+ 2) * (a n * b n) * C ≤ᶻ A * (b n * b n) + (a n * a n) * B
  cross = 0≤i-j⇒j≤i (≤-trans (sumZ-nonneg n (λ i → (a i * b n - a n * b i) * (a i * b n - a n * b i)) (λ i _ → square-nonneg (a i * b n - a n * b i))) (≤-reflexive (lag n a b (a n) (b n))))

private
  ratio-core : ∀ (d S T N : ℤ) → 0ℤ ≤ᶻ d → 0ℤ ≤ᶻ T → d ≤ᶻ N * S → S * S ≤ᶻ d * T → d ≤ᶻ (N * N) * T
  ratio-core (+ 0) S T N _ 0≤T _ _ =
    ≤-trans (≤-reflexive (PE.sym (*-zeroʳ (N * N)))) (≤-trans (*-monoˡ-≤-nonNeg (N * N) {{nonNegative (square-nonneg N)}} 0≤T) (≤-reflexive (PE.cong (λ t → (N * N) * t) PE.refl)))
    where open import Data.Integer.Properties using (*-zeroʳ)
  ratio-core (+ suc n) S T N _ 0≤T d≤NS SS≤dT =
    *-cancelʳ-≤-pos (+ suc n) ((N * N) * T) (+ suc n)
      (≤-trans (*-monoˡ-≤-nonNeg (+ suc n) d≤NS)
        (≤-trans (*-monoʳ-≤-nonNeg (N * S) {{nonNegative (≤-trans (+≤+ ℕ.z≤n) d≤NS)}} d≤NS)
          (≤-trans (≤-reflexive (sq-split N S))
            (≤-trans (*-monoˡ-≤-nonNeg (N * N) {{nonNegative (square-nonneg N)}} SS≤dT) (≤-reflexive (rearr N (+ suc n) T))))))
    where sq-split : ∀ N S → (N * S) * (N * S) ≡ (N * N) * (S * S)
          sq-split = solve-∀
          rearr : ∀ N d T → (N * N) * (d * T) ≡ ((N * N) * T) * d
          rearr = solve-∀
  ratio-core -[1+ n ] _ _ _ () _ _ _

-- d = Σ u², S = Σ uδ, Δ2 = Σ δ²: d ≤ N·S ⇒ d ≤ N²·Δ2.
ratio-bound : ∀ n (u δ : ℕ → ℤ) (N : ℤ) →
  sumZ n (λ k → u k * u k) ≤ᶻ N * sumZ n (λ k → u k * δ k) →
  sumZ n (λ k → u k * u k) ≤ᶻ (N * N) * sumZ n (λ k → δ k * δ k)
ratio-bound n u δ N le = ratio-core _ _ _ N (sumZ-nonneg n _ (λ k _ → square-nonneg (u k))) (sumZ-nonneg n _ (λ k _ → square-nonneg (δ k))) le (cauchy-schwarz n u δ)
