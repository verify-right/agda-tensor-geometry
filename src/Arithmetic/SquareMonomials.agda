{-# OPTIONS --safe --without-K #-}
-- The two vertex maps of one diagonal in the proof of Eto, Theorem 7.8 ("The values of T_C"), in
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Setting (`Arithmetic.SquareFilterExponent`'s header).  Fix n and h.  Eto's leg maps at the vertices a, a′ of
-- the diagonal, restricted to a fixed row h and a fixed node value ℓ with weight ω (the Vandermonde node weight
-- of `Arithmetic.EqualitySelector`/`Arithmetic.VandermondeInverse`), send the source letter (h, ℓ) to
--   a  : ω · ℓ^(n−h+v₁) · ε^(2hv₁)                         e(h, v₁),
--   a′ :     ℓ^(n−v₂)   · ε^(3n²−h²−2hv₂)                  e(h, v₂),
-- one summand of the sum over v₁ (resp. v₂) each. This module isolates a single matching pair of summands —
-- the entries at output labels v₁ (on a) and v₂ (on a′) — and proves they multiply to the single monomial that
-- `Arithmetic.SquareFilterExponent.filter-power`/`diagonal-exponent` record at g = 0 (no centre contribution):
--
--   a-entry ω ℓ ε v₁ · a′-entry ℓ ε v₂ ≈ ω · ℓ^(filter-power n h v₁ v₂ 0) · ε^(diagonal-exponent n h v₁ v₂ 0)
--                                                                                          (`monomial`).
--
-- Both ℓ and ε are tracked as powers of ring elements (`Arithmetic.VandermondeInverse.pw`), the same
-- representation `Arithmetic.EqualitySelector` and `Arithmetic.SquareFilterExponent` use for node values and for
-- the formal degeneration parameter; no polynomial ring of two indeterminates is built here. The weight ω is
-- the single Vandermonde node weight attached to a, matching the convention of
-- `Arithmetic.EqualitySelector.extraction`, where the weight sits only on the a-leg of a matching pair.
--
-- `k-monomial` reuses `monomial` verbatim for the second diagonal (b, b′), which carries labels k, u₁, u₂ in
-- place of h, v₁, v₂ — the two diagonals share the same vertex-map shape, differing only in which output labels
-- they carry, so no separate proof is needed.
--
-- Elementary ring bookkeeping built from `Arithmetic.EqualitySelector.pw-+` (powers add on multiplication) and a
-- commutative-ring reassociation; not a port of a formal source.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareMonomials {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; refl; sym; trans; *-cong)
open import Data.Nat.Base using (ℕ; zero; _+_; _∸_) renaming (_*_ to _ℕ*_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (cong to ≡-cong)
import Polynomial.IntegerSolver R as RS
open RS using (_:*_; _:=_)

open import Arithmetic.VandermondeInverse R using (pw)
open import Arithmetic.EqualitySelector R using (pw-+)
open import Arithmetic.SquareFilterExponent using (filter-power; diagonal-exponent)

------------------------------------------------------------------------
-- The two vertex maps of one diagonal, at fixed n, h.

module Diagonal (n h : ℕ) where

  -- The a-leg entry at output label v₁: weight ω times ℓ^(n−h+v₁) times ε^(2hv₁).
  a-entry : Carrier → Carrier → Carrier → ℕ → Carrier
  a-entry ω node ε v₁ = ω * pw node ((n ∸ h) + v₁) * pw ε (2 ℕ* h ℕ* v₁)

  -- The a′-leg entry at output label v₂: ℓ^(n−v₂) times ε^(3n²−h²−2hv₂).
  a′-entry : Carrier → Carrier → ℕ → Carrier
  a′-entry node ε v₂ = pw node (n ∸ v₂) * pw ε (3 ℕ* n ℕ* n ∸ (h ℕ* h + 2 ℕ* h ℕ* v₂))

  ----------------------------------------------------------------------
  -- Matching entries multiply to the single monomial recorded by `filter-power`/`diagonal-exponent` at g = 0.

  private
    -- filter-power n h v₁ v₂ 0 reduces, by definition, to ((n ∸ h) + v₁ + (n ∸ v₂)) + 0.
    fp0 : ∀ v₁ v₂ → filter-power n h v₁ v₂ 0 ≡ ((n ∸ h) + v₁) + (n ∸ v₂)
    fp0 v₁ v₂ = NP.+-identityʳ (((n ∸ h) + v₁) + (n ∸ v₂))

    -- diagonal-exponent n h v₁ v₂ 0 reduces, by definition, to (2hv₁ + (3n² ∸ (h² + 2hv₂))) + 0.
    de0 : ∀ v₁ v₂ → diagonal-exponent n h v₁ v₂ 0 ≡ 2 ℕ* h ℕ* v₁ + (3 ℕ* n ℕ* n ∸ (h ℕ* h + 2 ℕ* h ℕ* v₂))
    de0 v₁ v₂ = NP.+-identityʳ (2 ℕ* h ℕ* v₁ + (3 ℕ* n ℕ* n ∸ (h ℕ* h + 2 ℕ* h ℕ* v₂)))

  open CommutativeRing R using (reflexive)

  monomial : ∀ ω node ε v₁ v₂ →
    a-entry ω node ε v₁ * a′-entry node ε v₂
      ≈ ω * pw node (filter-power n h v₁ v₂ 0) * pw ε (diagonal-exponent n h v₁ v₂ 0)
  monomial ω node ε v₁ v₂ =
    trans reshuffle
      (*-cong (*-cong refl (sym ℓ-split)) (sym ε-split))
    where
    A = pw node ((n ∸ h) + v₁)
    B = pw ε (2 ℕ* h ℕ* v₁)
    Cc = pw node (n ∸ v₂)
    D = pw ε (3 ℕ* n ℕ* n ∸ (h ℕ* h + 2 ℕ* h ℕ* v₂))

    ℓ-split : pw node (filter-power n h v₁ v₂ 0) ≈ A * Cc
    ℓ-split = trans (reflexive (≡-cong (pw node) (fp0 v₁ v₂))) (pw-+ node ((n ∸ h) + v₁) (n ∸ v₂))

    ε-split : pw ε (diagonal-exponent n h v₁ v₂ 0) ≈ B * D
    ε-split = trans (reflexive (≡-cong (pw ε) (de0 v₁ v₂))) (pw-+ ε (2 ℕ* h ℕ* v₁) (3 ℕ* n ℕ* n ∸ (h ℕ* h + 2 ℕ* h ℕ* v₂)))

    reshuffle : (ω * A * B) * (Cc * D) ≈ ω * (A * Cc) * (B * D)
    reshuffle = RS.solve 5 (λ w a b x y → w :* a :* b :* (x :* y) := w :* (a :* x) :* (b :* y)) refl ω A B Cc D

------------------------------------------------------------------------
-- The second diagonal (b, b′) reuses the same vertex-map shape with labels k, u₁, u₂ in place of h, v₁, v₂.

module Diagonal′ (n k : ℕ) where
  open Diagonal n k public renaming (a-entry to b-entry; a′-entry to b′-entry; monomial to k-monomial)
