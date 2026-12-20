{-# OPTIONS --safe --without-K #-}
-- Clearing a power-of-two denominator out of a scaled residual.
--
-- A residual already carrying 2^q as a factor, z = 2^q · g, stays
-- divisible by any smaller power 2^b (b ≤ q) after multiplying by an
-- arbitrary integer numerator a: a·z = 2^b·(2^(q−b)·h) for h = a·g. This
-- is the exact factorization behind "numerator over denominator 2^b":
-- once a residual is known to carry q bits of the power of two, scaling
-- it by any integer and then dividing out only b ≤ q of those bits
-- leaves an *integer* quotient 2^(q−b)·h, not merely a divisibility
-- witness. The same holds for a finite sum of such products at a common
-- b, q, with h replaced by the matching sum H = Σ aᵢgᵢ.
--
-- The whole fact is the ring identity 2^q = 2^b·2^(q−b) (valid since
-- b ≤ q makes q − b exact) combined with associativity and commutativity
-- of integer multiplication; the sum case additionally distributes a
-- constant factor over a finite sum twice. No new divisibility
-- machinery is introduced — `^-+` is the same exponent-splitting lemma
-- already used in `Matrix.DivisibilityBudget` (and, through it, in
-- `Arithmetic.MinorExponent`).
--
-- Source: `Matrix.DivisibilityBudget` at the pinned revision used
-- elsewhere in this queue:
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/DivisibilityBudget.agda
-- Context (not a port of a numbered theorem, only the supporting
-- arithmetic): "Arithmetic tensor geometry",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.DenominatorLoss where

open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties
  using (+-*-commutativeRing; *-assoc; *-comm)
open import Data.Nat.Base using (ℕ; _≤_; _∸_)
open import Data.Nat.Properties using (m+[n∸m]≡n; ≤-refl; n∸n≡0)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ-syntax; _,_; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; trans; sym)

open import Matrix.DivisibilityBudget +-*-commutativeRing public
  using (_^_; ^-+)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring +-*-commutativeRing)
  public using (sum; sum-cong-≗; *-distribˡ-sum)

------------------------------------------------------------------------
-- The numerator exponent, base 2 as an integer.

two : ℤ
two = + 2

------------------------------------------------------------------------
-- Exponent splitting: 2^q = 2^b · 2^(q−b) when b ≤ q. This is `^-+`
-- transported along the exact natural-number identity b + (q−b) ≡ q.

two^-split : ∀ b q → b ≤ q → two ^ q ≡ two ^ b * two ^ (q ∸ b)
two^-split b q b≤q =
  trans (cong (two ^_) (sym (m+[n∸m]≡n b≤q))) (^-+ two b (q ∸ b))

------------------------------------------------------------------------
-- A reassociation of four ring elements, used once below: multiplying
-- `a` onto `B·(Q·g)` from the left is the same as multiplying it onto
-- `g` and keeping `B`, `Q` to the left. Stated generically since the
-- same rearrangement is needed again, with `a` and `g` replaced by
-- finite sums, in `denominator-loss-sum`.

private
  swap : ∀ a B Q g → a * (B * (Q * g)) ≡ B * (Q * (a * g))
  swap a B Q g =
    trans (sym (*-assoc a B (Q * g)))
    (trans (cong (_* (Q * g)) (*-comm a B))
    (trans (*-assoc B a (Q * g))
    (trans (cong (B *_) (sym (*-assoc a Q g)))
    (trans (cong (B *_) (cong (_* g) (*-comm a Q)))
           (cong (B *_) (*-assoc Q a g))))))

------------------------------------------------------------------------
-- Row 16: a single product.
--
-- For b ≤ q, a residual z = 2^q·g and a multiplier numerator a, the
-- product a·z keeps 2^b as a factor with integer quotient 2^(q−b)·h,
-- witnessed by h = a·g.

denominator-loss : ∀ b q (a g : ℤ) → b ≤ q →
  Σ[ h ∈ ℤ ] (a * (two ^ q * g) ≡ two ^ b * (two ^ (q ∸ b) * h))
denominator-loss b q a g b≤q = a * g , proof
  where
  proof : a * (two ^ q * g) ≡ two ^ b * (two ^ (q ∸ b) * (a * g))
  proof =
    trans (cong (λ u → a * (u * g)) (two^-split b q b≤q))
    (trans (cong (a *_) (*-assoc (two ^ b) (two ^ (q ∸ b)) g))
           (swap a (two ^ b) (two ^ (q ∸ b)) g))

-- Boundary case b = q: 2^(q−b) = 2^0 = 1, so the quotient is exactly h.
-- No separate proof is needed — `denominator-loss` already covers it,
-- since its only hypothesis is b ≤ q and q ≤ q holds unconditionally;
-- the statement below just records the specialization and that it
-- type-checks.

denominator-loss-boundary : ∀ q (a g : ℤ) →
  Σ[ h ∈ ℤ ] (a * (two ^ q * g) ≡ two ^ q * (two ^ 0 * h))
denominator-loss-boundary q a g with denominator-loss q q a g ≤-refl
... | h , eq = h , trans eq (cong (λ e → two ^ q * (two ^ e * h)) (n∸n≡0 q))

------------------------------------------------------------------------
-- The same fact for a finite family of products sharing b, q: the
-- quotient sum H = Σ aᵢ·gᵢ witnesses that the whole sum Σ aᵢzᵢ keeps
-- 2^b as a factor with integer quotient 2^(q−b)·H.

denominator-loss-sum : ∀ b q {n} (a g : Fin n → ℤ) → b ≤ q →
  Σ[ H ∈ ℤ ] (sum (λ i → a i * (two ^ q * g i)) ≡
              two ^ b * (two ^ (q ∸ b) * H))
denominator-loss-sum b q {n} a g b≤q = sum (λ i → a i * g i) , proof
  where
  proof : sum (λ i → a i * (two ^ q * g i)) ≡
          two ^ b * (two ^ (q ∸ b) * sum (λ i → a i * g i))
  proof =
    trans (sum-cong-≗ (λ i → proj₂ (denominator-loss b q (a i) (g i) b≤q)))
    (trans (sym (*-distribˡ-sum (two ^ b) (λ i → two ^ (q ∸ b) * (a i * g i))))
           (cong (two ^ b *_)
                 (sym (*-distribˡ-sum (two ^ (q ∸ b)) (λ i → a i * g i)))))
