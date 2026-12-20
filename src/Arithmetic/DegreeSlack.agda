{-# OPTIONS --safe --without-K #-}
-- Transferring a binomial bracket at t to a nearby rational s within a
-- factor of two of t.
--
-- `Arithmetic.DegreeBracket.binomial-bracket` brackets t = a/b between
-- adjacent binomial ratios at a chosen degree ℓ, up to a factor of four:
--
--   R₊/R ≤ t ≤ 4·R₊/R   and   R₋/R ≤ 1/t ≤ 4·R₋/R.
--
-- Eto's degree-choice argument (Lemma A.13) is applied not to t itself
-- but to a nearby rational approximation s, with t/2 ≤ s ≤ 2t (the
-- bracketing degree ℓ is chosen once, from s, and must also serve t).
-- This module transfers the bracket from t to s by cross-multiplying the
-- slack hypothesis t/2 ≤ s ≤ 2t into the four inequalities above,
-- replacing the factor of four by a factor of eight:
--
--   R₊/R ≤ 8s   and   s ≤ 8·R₊/R   (R₊≤8sR, sR≤8R₊)
--   R₋/R ≤ 8/s  and   1/s ≤ 8·R₋/R (R₋≤8R/s, R/s≤8R₋)
--
-- All inequalities are cross-multiplied, so the statements and proofs
-- use natural numbers only; a, b, c, d are the numerators and
-- denominators of t = a/b and s = c/d, with a and b positive so that
-- division by t makes sense (the proofs cancel a factor of a or b from
-- each inequality). c and d need not be positive: the four conclusions
-- hold as stated even when s = 0.
--
-- Source: Tokuhiro Eto, "The Integers We Thought We Knew", v1,
-- hexagon:2612.04265v1, https://hexagonmath.org/pdf/2612.04265v1#page=47 .
-- Eto's Lemma A.13 (used via `Arithmetic.DegreeBracket.binomial-bracket`)
-- picks the degree from a rational approximation s of the real ratio
-- t = exp τ; this module is the constructive bookkeeping step that
-- carries the resulting bound on R₊/R and R/R₋ back to t once the
-- approximation error |log s − log t| ≤ log 2, i.e. t/2 ≤ s ≤ 2t, is
-- known. It is not itself stated as a separate lemma in the source; it
-- is the cross-multiplication used implicitly when Eto substitutes a
-- rational approximation for the real number τ.
module Arithmetic.DegreeSlack where

open import Data.Nat.Base
  using (ℕ; suc; _*_; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Arithmetic.DegreeBracket as DegreeBracket
open DegreeBracket using (Bracket; BinomialBracket)

------------------------------------------------------------------------
-- The slack hypothesis t/2 ≤ s ≤ 2t, cross-multiplied.

record Slack (a b c d : ℕ) : Set where
  constructor slack
  field
    half-t≤s   : a * d ≤ 2 * (b * c)   -- t/2 ≤ s
    s≤double-t : c * b ≤ 2 * (a * d)   -- s ≤ 2t

------------------------------------------------------------------------
-- Weakening a factor-two bound to a factor-eight bound.

private
  2≤8 : 2 ≤ 8
  2≤8 = s≤s (s≤s z≤n)

  weaken : ∀ {m n} → m ≤ 2 * n → m ≤ 8 * n
  weaken {n = n} m≤2n = ℕP.≤-trans m≤2n (ℕP.*-monoˡ-≤ n 2≤8)

------------------------------------------------------------------------
-- The transferred bracket.

module _ {Q a b c d : ℕ} {{_ : NonZero a}} {{_ : NonZero b}}
         (B : Bracket Q a b) (bb : BinomialBracket B) (sl : Slack a b c d)
         where

  open BinomialBracket bb
  open Slack sl

  private
    R′  = DegreeBracket.R B
    R₊′ = DegreeBracket.R₊ B
    R₋′ = DegreeBracket.R₋ B

  record SlackBracket : Set where
    field
      R₊≤8sR  : R₊′ * d ≤ 8 * (R′ * c)    -- R₊/R ≤ 8s
      sR≤8R₊  : R′ * c ≤ 8 * (R₊′ * d)    -- s ≤ 8·R₊/R
      R₋≤8R/s : R₋′ * c ≤ 8 * (R′ * d)    -- R₋/R ≤ 8/s
      R/s≤8R₋ : R′ * d ≤ 8 * (R₋′ * c)    -- 1/s ≤ 8·R₋/R

  -- R₊*b ≤ R*a and t/2 ≤ s give R₊*d ≤ 2*(R*c); a factor two bound.
  private
    R₊≤2sR : R₊′ * d ≤ 2 * (R′ * c)
    R₊≤2sR = ℕP.*-cancelˡ-≤ b (begin
      b * (R₊′ * d)       ≡⟨ e₁ b R₊′ d ⟩
      (R₊′ * b) * d       ≤⟨ ℕP.*-monoˡ-≤ d R₊≤tR ⟩
      (R′ * a) * d        ≡⟨ e₂ R′ a d ⟩
      R′ * (a * d)        ≤⟨ ℕP.*-monoʳ-≤ R′ half-t≤s ⟩
      R′ * (2 * (b * c))  ≡⟨ e₃ R′ b c ⟩
      b * (2 * (R′ * c))  ∎)
      where
      open ℕP.≤-Reasoning
      e₁ : ∀ b R₊ d → b * (R₊ * d) ≡ (R₊ * b) * d
      e₁ = solve-∀
      e₂ : ∀ R a d → (R * a) * d ≡ R * (a * d)
      e₂ = solve-∀
      e₃ : ∀ R b c → R * (2 * (b * c)) ≡ b * (2 * (R * c))
      e₃ = solve-∀

  -- R*a ≤ 4*(R₊*b) and s ≤ 2t give R*c ≤ 8*(R₊*d) directly.
  private
    sR≤8R₊-proof : R′ * c ≤ 8 * (R₊′ * d)
    sR≤8R₊-proof = ℕP.*-cancelˡ-≤ b (begin
      b * (R′ * c)              ≡⟨ e₁ b R′ c ⟩
      R′ * (c * b)              ≤⟨ ℕP.*-monoʳ-≤ R′ s≤double-t ⟩
      R′ * (2 * (a * d))        ≡⟨ e₂ R′ a d ⟩
      2 * ((R′ * a) * d)        ≤⟨ ℕP.*-monoʳ-≤ 2 (ℕP.*-monoˡ-≤ d tR≤4R₊) ⟩
      2 * ((4 * (R₊′ * b)) * d) ≡⟨ e₃ R₊′ b d ⟩
      b * (8 * (R₊′ * d))       ∎)
      where
      open ℕP.≤-Reasoning
      e₁ : ∀ b R c → b * (R * c) ≡ R * (c * b)
      e₁ = solve-∀
      e₂ : ∀ R a d → R * (2 * (a * d)) ≡ 2 * ((R * a) * d)
      e₂ = solve-∀
      e₃ : ∀ R₊ b d → 2 * ((4 * (R₊ * b)) * d) ≡ b * (8 * (R₊ * d))
      e₃ = solve-∀

  -- R₋*a ≤ R*b and s ≤ 2t give R₋*c ≤ 2*(R*d); a factor two bound.
  private
    R₋≤2R/s : R₋′ * c ≤ 2 * (R′ * d)
    R₋≤2R/s = ℕP.*-cancelˡ-≤ a (begin
      a * (R₋′ * c)       ≡⟨ e₁ a R₋′ c ⟩
      (R₋′ * a) * c       ≤⟨ ℕP.*-monoˡ-≤ c R₋≤R/t ⟩
      (R′ * b) * c        ≡⟨ e₂ R′ b c ⟩
      R′ * (c * b)        ≤⟨ ℕP.*-monoʳ-≤ R′ s≤double-t ⟩
      R′ * (2 * (a * d))  ≡⟨ e₃ R′ a d ⟩
      a * (2 * (R′ * d))  ∎)
      where
      open ℕP.≤-Reasoning
      e₁ : ∀ a R₋ c → a * (R₋ * c) ≡ (R₋ * a) * c
      e₁ = solve-∀
      e₂ : ∀ R b c → (R * b) * c ≡ R * (c * b)
      e₂ = solve-∀
      e₃ : ∀ R a d → R * (2 * (a * d)) ≡ a * (2 * (R * d))
      e₃ = solve-∀

  -- R*b ≤ 4*(R₋*a) and t/2 ≤ s give R*d ≤ 8*(R₋*c) directly.
  private
    R/s≤8R₋-proof : R′ * d ≤ 8 * (R₋′ * c)
    R/s≤8R₋-proof = ℕP.*-cancelˡ-≤ b (begin
      b * (R′ * d)              ≡⟨ e₁ b R′ d ⟩
      (R′ * b) * d              ≤⟨ ℕP.*-monoˡ-≤ d R/t≤4R₋ ⟩
      (4 * (R₋′ * a)) * d       ≡⟨ e₂ R₋′ a d ⟩
      4 * (R₋′ * (a * d))       ≤⟨ ℕP.*-monoʳ-≤ 4 (ℕP.*-monoʳ-≤ R₋′ half-t≤s) ⟩
      4 * (R₋′ * (2 * (b * c))) ≡⟨ e₃ R₋′ b c ⟩
      b * (8 * (R₋′ * c))       ∎)
      where
      open ℕP.≤-Reasoning
      e₁ : ∀ b R d → b * (R * d) ≡ (R * b) * d
      e₁ = solve-∀
      e₂ : ∀ R₋ a d → (4 * (R₋ * a)) * d ≡ 4 * (R₋ * (a * d))
      e₂ = solve-∀
      e₃ : ∀ R₋ b c → 4 * (R₋ * (2 * (b * c))) ≡ b * (8 * (R₋ * c))
      e₃ = solve-∀

  slack-bracket : SlackBracket
  slack-bracket = record
    { R₊≤8sR  = weaken {n = R′ * c} R₊≤2sR
    ; sR≤8R₊  = sR≤8R₊-proof
    ; R₋≤8R/s = weaken {n = R′ * d} R₋≤2R/s
    ; R/s≤8R₋ = R/s≤8R₋-proof
    }
