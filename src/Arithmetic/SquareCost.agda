{-# OPTIONS --safe --without-K #-}
-- Queue row 05, "SquareCost": the subtraction bound 4*q^m ∸ 3 ≤ 4*q^m,
-- and the "cleared implication" that turns a bound on q^(8*m) in terms
-- of (4*q^m ∸ 3)^4 into a bound on q^(4*m) alone, by cancelling a
-- positive power of q.
--
-- Read literally the queue entry asks:
--   q^(8m) ≤ C^m · (4q^m − 3)^4  ⇒  q^(4m) ≤ 4^4 · C^m          (q ≥ 1)
-- This literal statement is exactly what is proved below; no
-- adjustment to the queue's wording was needed. The arithmetic
-- underlying it:
--   * q^(8m) = (q^(4m))^2 = x·x, writing x := q^(4m);
--   * 4q^m − 3 ≤ 4q^m, so (4q^m − 3)^4 ≤ (4q^m)^4 = 4^4·q^(4m) = 4^4·x
--     by monotonicity of _^4 in the base (natural subtraction only
--     shrinks a number, so the hypothesis q ≥ 1 is not needed for this
--     step — it is total over all of ℕ);
--   * hence x·x = q^(8m) ≤ C^m·(4q^m−3)^4 ≤ C^m·(4^4·x) = x·(4^4·C^m);
--   * x = q^(4m) > 0 since q ≥ 1, so x·x ≤ x·(4^4·C^m) cancels to
--     x ≤ 4^4·C^m — this is the "positive cancellation" the queue asks
--     for, and q ≥ 1 is exactly the hypothesis it is used under.
--
-- Natural subtraction `_∸_` is used (not integer subtraction): it is
-- total, and 4*q^m ∸ 3 ≤ 4*q^m holds unconditionally, including the
-- truncated case 4*q^m < 3. This matches the ℕ-only style already used
-- for this kind of bound, e.g. `Arithmetic.MinorExponent`.
--
-- Context (not a numbered theorem in the source; the supporting
-- arithmetic for an exponent-clearing step in the "short route"
-- argument): "Arithmetic tensor geometry",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.SquareCost where

open import Data.Nat.Base using (ℕ; _≤_; _<_; _∸_; _^_; _*_; NonZero; >-nonZero)
open import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; trans; sym)

------------------------------------------------------------------------
-- Part 1: the subtraction bound. Holds for every q, m (no positivity
-- needed, since `_∸_` is total and only ever shrinks its argument).

subtract-three-≤ : ∀ q m → 4 * q ^ m ∸ 3 ≤ 4 * q ^ m
subtract-three-≤ q m = ℕP.m∸n≤m (4 * q ^ m) 3

------------------------------------------------------------------------
-- Part 2: the cleared implication.

-- 8*m = 4*m*2, so q^(8*m) = (q^(4*m))^2. Pure ring rearrangement.
private
  eight-m≡four-m*2 : ∀ m → 4 * m * 2 ≡ 8 * m
  eight-m≡four-m*2 m =
    trans (ℕP.*-assoc 4 m 2)
      (trans (cong (4 *_) (ℕP.*-comm m 2)) (sym (ℕP.*-assoc 4 2 m)))

  sq≡self*self : ∀ x → x ^ 2 ≡ x * x
  sq≡self*self x = cong (x *_) (ℕP.*-identityʳ x)

  q^8m≡x*x : ∀ q m → q ^ (8 * m) ≡ (q ^ (4 * m)) * (q ^ (4 * m))
  q^8m≡x*x q m =
    trans (sym (cong (q ^_) (eight-m≡four-m*2 m)))
      (trans (sym (ℕP.^-*-assoc q (4 * m) 2)) (sq≡self*self (q ^ (4 * m))))

  -- (4*q^m − 3)^4 ≤ (4*q^m)^4 = 4^4 * q^(4*m)
  cleared-bound : ∀ q m → (4 * q ^ m ∸ 3) ^ 4 ≤ 4 ^ 4 * q ^ (4 * m)
  cleared-bound q m = ℕP.≤-trans
    (ℕP.^-monoˡ-≤ 4 (subtract-three-≤ q m))
    (ℕP.≤-reflexive
      (trans (ℕP.^-distribʳ-* 4 4 (q ^ m))
        (cong (4 ^ 4 *_) (trans (ℕP.^-*-assoc q m 4) (cong (q ^_) (ℕP.*-comm m 4))))))

square-cost-cleared :
  ∀ q m C → 1 ≤ q →
  q ^ (8 * m) ≤ C ^ m * (4 * q ^ m ∸ 3) ^ 4 →
  q ^ (4 * m) ≤ 4 ^ 4 * C ^ m
square-cost-cleared q m C 1≤q hyp = ℕP.*-cancelˡ-≤ x {{nzx}} final
  where
  x : ℕ
  x = q ^ (4 * m)

  nzq : NonZero q
  nzq = >-nonZero 1≤q

  nzx : NonZero x
  nzx = >-nonZero (ℕP.m^n>0 q {{nzq}} (4 * m))

  xx≤C^m*4^4x : x * x ≤ C ^ m * (4 ^ 4 * x)
  xx≤C^m*4^4x = ℕP.≤-trans
    (ℕP.≤-reflexive (sym (q^8m≡x*x q m)))
    (ℕP.≤-trans hyp (ℕP.*-monoʳ-≤ (C ^ m) (cleared-bound q m)))

  rearrange : C ^ m * (4 ^ 4 * x) ≡ x * (4 ^ 4 * C ^ m)
  rearrange =
    trans (sym (ℕP.*-assoc (C ^ m) (4 ^ 4) x))
      (trans (cong (_* x) (ℕP.*-comm (C ^ m) (4 ^ 4))) (ℕP.*-comm (4 ^ 4 * C ^ m) x))

  final : x * x ≤ x * (4 ^ 4 * C ^ m)
  final = ℕP.≤-trans xx≤C^m*4^4x (ℕP.≤-reflexive rearrange)
