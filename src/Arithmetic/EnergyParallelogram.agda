{-# OPTIONS --safe --without-K #-}
-- The parallelogram law for the energy (squared Frobenius norm) of integer
-- matrices of the same shape:
--
--     energy (X + Y) + energy (X - Y) = 2 * (energy X + energy Y),
--
-- and the consequence energy (X + Y) ≤ 2 * (energy X + energy Y), since
-- energy is a sum of squares and hence never negative. This is the matrix
-- form of the classical parallelogram identity ‖x+y‖² + ‖x−y‖² = 2‖x‖² +
-- 2‖y‖² for the Frobenius inner product; Mathlib's real/complex counterpart
-- is `norm_add_sq_add_norm_sub_sq_eq_two` / `parallelogram_identity`
-- (Mathlib/Analysis/InnerProductSpace/Basic.lean). It follows entrywise from
-- the ring identity (x+y)² + (x-y)² = 2x² + 2y² and additivity of the finite
-- double sum, exactly as `Arithmetic.EnergyPolarization.energy-polarization`
-- derives its cross-term identity from (x-y)² + 2xy = x² + y²; this file
-- reuses that file's `_-ᴹ_` and repeats its private `Σ²`, `Σ²-+`, `Σ²-*`
-- helpers (kept private there, so not importable) under the same entrywise
-- scalar-identity technique.
--
-- Application: for two-error splits P : Split d Y, Q : Split d Z
-- (`Integer.TwoError`), the low error of their sum `add P Q` is the
-- entrywise sum of the two low errors, L (add P Q) = L P + L Q (`add-L`),
-- so the parallelogram bound gives
--
--     energy (L (add P Q)) ≤ 2 * (energy (L P) + energy (L Q))
--
-- (`add-residual-bound`), an energy budget for the combined low error of a
-- sum of splits in terms of the two inputs' low errors.
module Arithmetic.EnergyParallelogram where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Integer.Base
  using (ℤ; +_; -[1+_]; _+_; _-_; _*_; _≤_; +≤+; 0ℤ; nonNegative)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base using (zero; suc; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong; cong₂)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R
  using (Matrix; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Frobenius R using (energy)
open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring R)
  using (∑-distrib-+)
open import Arithmetic.EnergyPolarization using (_-ᴹ_)
open import Integer.TwoError using (Split; add; module Split)
open ≡-Reasoning

-- Entrywise sum of two integer matrices of the same shape. No such
-- primitive exists yet in `Matrix.Base`/`Matrix.Kronecker`; `_-ᴹ_` is
-- `Arithmetic.EnergyPolarization`'s (reused, not redefined).
infixl 6 _+ᴹ_
_+ᴹ_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(X +ᴹ Y) i j = X i j + Y i j

private
  -- The double sum Σᵢ Σⱼ over an m×n index set (mirrors
  -- `Arithmetic.EnergyPolarization`'s private helper of the same name,
  -- which cannot be imported since it is private there).
  Σ² : ∀ {m n} → Matrix m n → ℤ
  Σ² {m} {n} f = sum {m} (λ i → sum {n} (λ j → f i j))

  Σ²-+ : ∀ {m n} (f g : Matrix m n) →
    Σ² (λ i j → f i j + g i j) ≡ Σ² f + Σ² g
  Σ²-+ {m} {n} f g = begin
    Σ² (λ i j → f i j + g i j)
      ≡⟨ sum-cong-≋ {m} (λ i → ∑-distrib-+ {n} (f i) (g i)) ⟩
    sum {m} (λ i → sum {n} (f i) + sum {n} (g i))
      ≡⟨ ∑-distrib-+ {m} (λ i → sum {n} (f i)) (λ i → sum {n} (g i)) ⟩
    Σ² f + Σ² g
      ∎

  Σ²-* : ∀ {m n} (c : ℤ) (f : Matrix m n) → c * Σ² f ≡ Σ² (λ i j → c * f i j)
  Σ²-* {m} {n} c f = begin
    c * Σ² f
      ≡⟨ *-distribˡ-sum {m} c (λ i → sum {n} (f i)) ⟩
    sum {m} (λ i → c * sum {n} (f i))
      ≡⟨ sum-cong-≋ {m} (λ i → *-distribˡ-sum {n} c (f i)) ⟩
    Σ² (λ i j → c * f i j)
      ∎

  -- (x+y)² + (x−y)² = 2x² + 2y², a commutative ring identity.
  parallelogram : ∀ x y →
    (x + y) * (x + y) + (x - y) * (x - y) ≡ + 2 * (x * x) + + 2 * (y * y)
  parallelogram = solve-∀

  -- 2a + 2b = 2(a+b), used to recombine the two scaled energies.
  double-+ : ∀ a b → + 2 * a + + 2 * b ≡ + 2 * (a + b)
  double-+ = solve-∀

  -- x² ≥ 0 for every integer x: energy is a sum of squares.
  sq-nonneg : ∀ x → 0ℤ ≤ x * x
  sq-nonneg (+ zero) = +≤+ z≤n
  sq-nonneg (+ suc n) = +≤+ z≤n
  sq-nonneg (-[1+ n ]) = +≤+ z≤n

  sum-nonneg : ∀ {n} (f : Fin n → ℤ) → (∀ i → 0ℤ ≤ f i) → 0ℤ ≤ sum f
  sum-nonneg {zero} f h = Z.≤-refl
  sum-nonneg {suc n} f h = Z.≤-trans
    (Z.≤-reflexive (sym (Z.+-identityˡ 0ℤ)))
    (Z.+-mono-≤ (h zero) (sum-nonneg (λ i → f (suc i)) (λ i → h (suc i))))

------------------------------------------------------------------------
-- The parallelogram identity and the resulting bound

-- energy (X + Y) + energy (X − Y) = 2 · (energy X + energy Y). Both
-- energies unfold definitionally to double sums of entrywise squares, so
-- the proof is `parallelogram` under the double sum, combined by `Σ²-+`
-- and `Σ²-*`, exactly as in `Arithmetic.EnergyPolarization`.
energy-parallelogram : ∀ {m n} (X Y : Matrix m n) →
  energy (X +ᴹ Y) + energy (X -ᴹ Y) ≡ + 2 * (energy X + energy Y)
energy-parallelogram {m} {n} X Y = begin
  energy (X +ᴹ Y) + energy (X -ᴹ Y)
    ≡⟨⟩
  Σ² (λ i j → (X i j + Y i j) * (X i j + Y i j))
    + Σ² (λ i j → (X i j - Y i j) * (X i j - Y i j))
    ≡⟨ sym (Σ²-+ (λ i j → (X i j + Y i j) * (X i j + Y i j))
                 (λ i j → (X i j - Y i j) * (X i j - Y i j))) ⟩
  Σ² (λ i j → (X i j + Y i j) * (X i j + Y i j)
            + (X i j - Y i j) * (X i j - Y i j))
    ≡⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {n} (λ j → parallelogram (X i j) (Y i j))) ⟩
  Σ² (λ i j → + 2 * (X i j * X i j) + + 2 * (Y i j * Y i j))
    ≡⟨ Σ²-+ (λ i j → + 2 * (X i j * X i j)) (λ i j → + 2 * (Y i j * Y i j)) ⟩
  Σ² (λ i j → + 2 * (X i j * X i j)) + Σ² (λ i j → + 2 * (Y i j * Y i j))
    ≡⟨ cong₂ _+_ (sym (Σ²-* (+ 2) (λ i j → X i j * X i j)))
                 (sym (Σ²-* (+ 2) (λ i j → Y i j * Y i j))) ⟩
  + 2 * energy X + + 2 * energy Y
    ≡⟨ double-+ (energy X) (energy Y) ⟩
  + 2 * (energy X + energy Y)
    ∎

-- Energy is never negative: it is a double sum of squares.
energy-nonneg : ∀ {m n} (X : Matrix m n) → 0ℤ ≤ energy X
energy-nonneg {m} {n} X = sum-nonneg {m} (λ i → sum {n} (λ j → X i j * X i j))
  (λ i → sum-nonneg {n} (λ j → X i j * X i j) (λ j → sq-nonneg (X i j)))

-- energy (X + Y) ≤ 2 · (energy X + energy Y). From the parallelogram
-- identity, since energy (X − Y) ≥ 0, dropping it from the left-hand side
-- only decreases it.
energy-add-bound : ∀ {m n} (X Y : Matrix m n) →
  energy (X +ᴹ Y) ≤ + 2 * (energy X + energy Y)
energy-add-bound X Y = Z.≤-trans
  (Z.i≤i+j (energy (X +ᴹ Y)) (energy (X -ᴹ Y))
    {{nonNegative (energy-nonneg (X -ᴹ Y))}})
  (Z.≤-reflexive (energy-parallelogram X Y))

------------------------------------------------------------------------
-- Application: the residual of `Integer.TwoError.add`

open Split

-- The low error of a sum of splits is the entrywise sum of the two low
-- errors: L (add P Q) = L P + L Q. `add P Q` has Y-component
-- λ i j → Y i j + Z i j and C-component λ i j → C P i j + C Q i j, so
-- this is the ring identity (c+e) − (a+b) ≡ (c−a) + (e−b) at
-- a = C P i j, c = Y i j, b = C Q i j, e = Z i j — the same identity
-- `Integer.TwoError`'s own `add` uses (there named `plus`, private) to
-- show d divides the new high error.
private
  regroup : ∀ a c b e → (c + e) - (a + b) ≡ (c - a) + (e - b)
  regroup = solve-∀

add-L : ∀ {m n d} {Y Z : Matrix m n} (P : Split d Y) (Q : Split d Z) →
  ∀ i j → L (add P Q) i j ≡ (L P +ᴹ L Q) i j
add-L {Y = Y} {Z = Z} P Q i j = regroup (C P i j) (Y i j) (C Q i j) (Z i j)

-- energy (L (add P Q)) ≤ 2 · (energy (L P) + energy (L Q)): the energy
-- budget for the combined low error of a sum of two-error splits, in
-- terms of the two inputs' low-error energies.
add-residual-bound : ∀ {m n d} {Y Z : Matrix m n} (P : Split d Y) (Q : Split d Z) →
  energy (L (add P Q)) ≤ + 2 * (energy (L P) + energy (L Q))
add-residual-bound P Q = Z.≤-trans
  (Z.≤-reflexive (sum-cong-≋ (λ i → sum-cong-≋ (λ j →
    cong₂ _*_ (add-L P Q i j) (add-L P Q i j)))))
  (energy-add-bound (L P) (L Q))
