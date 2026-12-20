{-# OPTIONS --safe --without-K #-}
-- Choosing an exterior degree whose adjacent binomial ratios bracket a
-- given rational.
--
-- Let Q ≥ 2 and R = C(Q, ℓ), R₊ = C(Q, ℓ + 1), R₋ = C(Q, ℓ − 1). The adjacent
-- ratios are
--
--   ρ(ℓ) = R₊/R = (Q − ℓ)/(ℓ + 1),   R/R₋ = ρ(ℓ − 1) = (Q − ℓ + 1)/ℓ.
--
-- ρ decreases from ρ(0) = Q to ρ(Q − 1) = 1/Q, so the intervals
-- [ρ(ℓ), ρ(ℓ − 1)] for 1 ≤ ℓ ≤ Q − 1 cover [1/Q, Q]. For a rational
-- t = a/b with 1/Q ≤ t ≤ Q, a linear search over ℓ therefore finds
--
--   ρ(ℓ) ≤ t ≤ ρ(ℓ − 1)                                    (`degree-bracket`).
--
-- For 1 ≤ ℓ ≤ Q − 1 the quotient of adjacent ratios is
-- ρ(ℓ − 1)/ρ(ℓ) = (1 + 1/(Q − ℓ))(1 + 1/ℓ) ≤ 4 (`ratio-gap`), hence also
-- t ≤ 4ρ(ℓ) and ρ(ℓ − 1) ≤ 4t. In binomial form (`binomial-bracket`):
--
--   R₊/R ≤ t ≤ 4 R₊/R   and   R₋/R ≤ 1/t ≤ 4 R₋/R.
--
-- All comparisons are cross-multiplied, so the statements and the search
-- use natural numbers only. The hypotheses are Q ≥ 2 and b ≤ Qa, a ≤ Qb;
-- positivity of a and b is not needed.
--
-- Source: Tokuhiro Eto, "The Integers We Thought We Knew", v1,
-- Lemma A.13 (Choice of the degree), hexagon:2612.04265v1,
-- https://hexagonmath.org/pdf/2612.04265v1#page=47 :
-- if Q ≥ 2 and |τ| ≤ log Q, there is 1 ≤ ℓ ≤ Q − 1 with
-- |log(R₊/R) − τ| ≤ 2 log 2 and |log(R₋/R) + τ| ≤ 4 log 2.
-- `binomial-bracket` is its constructive counterpart for t = exp τ
-- rational. Taking logarithms gives
-- −2 log 2 ≤ log(R₊/R) − τ ≤ 0 and −2 log 2 ≤ log(R₋/R) + τ ≤ 0,
-- which implies the paper's bounds. Eto chooses the largest ℓ with
-- ρ(ℓ) ≥ t; choosing ℓ with ρ(ℓ) ≤ t ≤ ρ(ℓ − 1) instead puts both ratios
-- within factor 4. Eto's proof of Theorem A.11 uses only the upper bounds
-- log(R₊/R) ≤ τ + 2 log 2 and log(R₋/R) ≤ −τ + 4 log 2; here they hold
-- without slack. A real τ needs a rational approximation of exp τ, which
-- is not formalized here.
module Arithmetic.DegreeBracket where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; s≤s; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (choose; adjacent)

------------------------------------------------------------------------
-- Bracketing data
--
-- The degree is ℓ = suc k and its complement Q − ℓ = suc j, so
-- 1 ≤ ℓ ≤ Q − 1 holds by construction. In this notation
-- ρ(ℓ) = (suc j)/(2 + k) and ρ(ℓ − 1) = (2 + j)/(suc k).

record Bracket (Q a b : ℕ) : Set where
  constructor bracket
  field
    k j   : ℕ
    split : suc k + suc j ≡ Q
    below : suc j * b ≤ suc (suc k) * a    -- ρ(ℓ) ≤ a/b
    above : suc k * a ≤ suc (suc j) * b    -- a/b ≤ ρ(ℓ − 1)

  ℓ : ℕ
  ℓ = suc k

------------------------------------------------------------------------
-- The search

-- Move ℓ upward from suc k while ρ(ℓ) > t. The invariant is t ≤ ρ(ℓ − 1).
-- At ℓ = Q − 1 the hypothesis 1/Q ≤ t gives ρ(Q − 1) ≤ t.
private
  search : ∀ {Q a b} k j → suc k + suc j ≡ Q → b ≤ Q * a →
           suc k * a ≤ suc (suc j) * b → Bracket Q a b
  search {Q} {a} {b} k zero e hb ha = bracket k zero e lower ha
    where
    Q≡ : Q ≡ suc (suc k)
    Q≡ = trans (sym e) (ℕP.+-comm (suc k) 1)
    lower : 1 * b ≤ suc (suc k) * a
    lower = subst (_≤ suc (suc k) * a) (sym (ℕP.*-identityˡ b))
                  (subst (λ q → b ≤ q * a) Q≡ hb)
  search {a = a} {b} k (suc j) e hb ha
    with ℕP.≤-total (suc (suc j) * b) (suc (suc k) * a)
  ... | inj₁ lo = bracket k (suc j) e lo ha
  ... | inj₂ hi = search (suc k) j (trans (sym (ℕP.+-suc (suc k) (suc j))) e) hb hi

-- Eto, Lemma A.13, in bracketing form.
degree-bracket : ∀ {Q a b} → 2 ≤ Q → b ≤ Q * a → a ≤ Q * b → Bracket Q a b
degree-bracket {suc zero} (s≤s ()) _ _
degree-bracket {suc (suc n)} {a} {b} _ hb ha =
  search 0 n refl hb (subst (_≤ suc (suc n) * b) (sym (ℕP.*-identityˡ a)) ha)

------------------------------------------------------------------------
-- Adjacent ratios differ by at most a factor of four

private
  double : ∀ m → suc (suc m) ≤ 2 * suc m
  double m = subst (suc (suc m) ≤_) (eq m) (ℕP.m≤m+n (suc (suc m)) m)
    where
    eq : ∀ m → suc (suc m) + m ≡ 2 * suc m
    eq = solve-∀

-- (2 + m)(2 + n) ≤ 4(1 + m)(1 + n); with m = Q − ℓ − 1, n = ℓ − 1 this is
-- ρ(ℓ − 1) ≤ 4ρ(ℓ).
ratio-gap : ∀ m n → suc (suc m) * suc (suc n) ≤ 4 * (suc m * suc n)
ratio-gap m n = subst (suc (suc m) * suc (suc n) ≤_) (eq m n)
                      (ℕP.*-mono-≤ (double m) (double n))
  where
  eq : ∀ m n → 2 * suc m * (2 * suc n) ≡ 4 * (suc m * suc n)
  eq = solve-∀

-- If x/y ≤ q/p and q/p ≤ c·s/r then x/y ≤ c·s/r, cross-multiplied.
private
  chain : ∀ p {q r s x y c} .{{_ : NonZero p}} →
          p * x ≤ q * y → r * q ≤ c * (p * s) → r * x ≤ c * (s * y)
  chain p {q} {r} {s} {x} {y} {c} px≤qy rq≤cps = ℕP.*-cancelˡ-≤ p (begin
    p * (r * x)        ≡⟨ e₁ p r x ⟩
    r * (p * x)        ≤⟨ ℕP.*-monoʳ-≤ r px≤qy ⟩
    r * (q * y)        ≡⟨ e₂ r q y ⟩
    r * q * y          ≤⟨ ℕP.*-monoˡ-≤ y rq≤cps ⟩
    c * (p * s) * y    ≡⟨ e₃ c p s y ⟩
    p * (c * (s * y))  ∎)
    where
    open ℕP.≤-Reasoning
    e₁ : ∀ p r x → p * (r * x) ≡ r * (p * x)
    e₁ = solve-∀
    e₂ : ∀ r q y → r * (q * y) ≡ r * q * y
    e₂ = solve-∀
    e₃ : ∀ c p s y → c * (p * s) * y ≡ p * (c * (s * y))
    e₃ = solve-∀

module _ {Q a b : ℕ} (B : Bracket Q a b) where
  open Bracket B

  -- a/b ≤ 4ρ(ℓ).
  above-four : suc (suc k) * a ≤ 4 * (suc j * b)
  above-four = chain (suc k) {q = suc (suc j)} {r = suc (suc k)} {s = suc j} {x = a} {y = b} {c = 4} above (ratio-gap k j)

  -- ρ(ℓ − 1) ≤ 4·a/b.
  below-four : suc (suc j) * b ≤ 4 * (suc k * a)
  below-four = chain (suc j) {q = suc (suc k)} {r = suc (suc j)} {s = suc k} {x = b} {y = a} {c = 4} below (ratio-gap j k)

------------------------------------------------------------------------
-- Binomial form

private
  -- d·X = c·Y and c·x ≤ d·y give X·x ≤ Y·y.
  cross : ∀ d {c X Y x y} .{{_ : NonZero d}} →
          d * X ≡ c * Y → c * x ≤ d * y → X * x ≤ Y * y
  cross d {c} {X} {Y} {x} {y} dX≡cY cx≤dy = ℕP.*-cancelˡ-≤ d (begin
    d * (X * x)  ≡⟨ e₁ d X x ⟩
    d * X * x    ≡⟨ cong (_* x) dX≡cY ⟩
    c * Y * x    ≡⟨ e₂ c Y x ⟩
    Y * (c * x)  ≤⟨ ℕP.*-monoʳ-≤ Y cx≤dy ⟩
    Y * (d * y)  ≡⟨ e₃ Y d y ⟩
    d * (Y * y)  ∎)
    where
    open ℕP.≤-Reasoning
    e₁ : ∀ d X x → d * (X * x) ≡ d * X * x
    e₁ = solve-∀
    e₂ : ∀ c Y x → c * Y * x ≡ Y * (c * x)
    e₂ = solve-∀
    e₃ : ∀ Y d y → Y * (d * y) ≡ d * (Y * y)
    e₃ = solve-∀

  -- d·X = c·Y and d·x ≤ m·(c·y) give Y·x ≤ m·(X·y).
  cross-four : ∀ d {c X Y x y m} .{{_ : NonZero d}} →
               d * X ≡ c * Y → d * x ≤ m * (c * y) → Y * x ≤ m * (X * y)
  cross-four d {c} {X} {Y} {x} {y} {m} dX≡cY dx≤mcy = ℕP.*-cancelˡ-≤ d (begin
    d * (Y * x)        ≡⟨ e₁ d Y x ⟩
    Y * (d * x)        ≤⟨ ℕP.*-monoʳ-≤ Y dx≤mcy ⟩
    Y * (m * (c * y))  ≡⟨ e₂ Y m c y ⟩
    m * (c * Y * y)    ≡⟨ cong (λ z → m * (z * y)) (sym dX≡cY) ⟩
    m * (d * X * y)    ≡⟨ e₃ m d X y ⟩
    d * (m * (X * y))  ∎)
    where
    open ℕP.≤-Reasoning
    e₁ : ∀ d Y x → d * (Y * x) ≡ Y * (d * x)
    e₁ = solve-∀
    e₂ : ∀ Y m c y → Y * (m * (c * y)) ≡ m * (c * Y * y)
    e₂ = solve-∀
    e₃ : ∀ m d X y → m * (d * X * y) ≡ d * (m * (X * y))
    e₃ = solve-∀

module _ {Q a b : ℕ} (B : Bracket Q a b) where
  open Bracket B

  R R₊ R₋ : ℕ
  R  = choose Q (suc k)
  R₊ = choose Q (suc (suc k))
  R₋ = choose Q k

  -- R₊/R = ρ(ℓ).
  ratio₊ : suc (suc k) * R₊ ≡ suc j * R
  ratio₊ = trans (adjacent Q (suc k))
                 (cong (_* R) (trans (cong (_∸ suc k) (sym split))
                                     (ℕP.m+n∸m≡n (suc k) (suc j))))

  -- R/R₋ = ρ(ℓ − 1).
  ratio₋ : suc (suc j) * R₋ ≡ suc k * R
  ratio₋ = sym (trans (adjacent Q k)
                      (cong (_* R₋) (trans (cong (_∸ k) Q≡)
                                           (ℕP.m+n∸m≡n k (suc (suc j))))))
    where
    Q≡ : Q ≡ k + suc (suc j)
    Q≡ = trans (sym split) (sym (ℕP.+-suc k (suc j)))

  -- Eto, Lemma A.13, in binomial form:
  -- R₊/R ≤ t ≤ 4R₊/R and R₋/R ≤ 1/t ≤ 4R₋/R for t = a/b.
  record BinomialBracket : Set where
    field
      R₊≤tR  : R₊ * b ≤ R * a
      tR≤4R₊ : R * a ≤ 4 * (R₊ * b)
      R₋≤R/t : R₋ * a ≤ R * b
      R/t≤4R₋ : R * b ≤ 4 * (R₋ * a)

  binomial-bracket : BinomialBracket
  binomial-bracket = record
    { R₊≤tR   = cross (suc (suc k)) {c = suc j} {X = R₊} {Y = R} {x = b} {y = a} ratio₊ below
    ; tR≤4R₊  = cross-four (suc (suc k)) {c = suc j} {X = R₊} {Y = R} {x = a} {y = b} {m = 4} ratio₊ (above-four B)
    ; R₋≤R/t  = cross (suc (suc j)) {c = suc k} {X = R₋} {Y = R} {x = a} {y = b} ratio₋ above
    ; R/t≤4R₋ = cross-four (suc (suc j)) {c = suc k} {X = R₋} {Y = R} {x = b} {y = a} {m = 4} ratio₋ (below-four B)
    }
