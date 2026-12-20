{-# OPTIONS --safe --without-K #-}
-- Transporting the tolerance predicate `Within u v` across integer rescaling.
--
-- `Integer.TwoError.Split d Y` (agda-linear-algebra, pinned commit
-- e1633a8a3b0fa7303aada1072b2a004b98fa9303,
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda)
-- records a corrected approximation A ≤d-close≥ C of an integer matrix Y,
-- with L = Y − C the low error, and compares L against Y through the
-- relative Frobenius tolerance
--   Within u v = (suc v)² · energy L ≤ u² · energy Y.
-- `Arithmetic.SplitRescale.rescale t P : Split (t·d) (λ i j → t·Y i j)`
-- scales both projections of P by an integer t, so its derived low error
-- scales entrywise by t (`L-scale`) and `Arithmetic.EnergyScale.energy-scale`
-- gives `energy (t·M) ≡ t² · energy M` for any integer matrix M. Combining
-- the two:
--   energy (L (rescale t P)) ≡ t² · energy (L P)
--   energy (λ i j → t · Y i j) ≡ t² · energy Y
-- so both sides of the defining inequality of `Within u v (rescale t P)`
-- are the corresponding side of `Within u v P`, scaled by the common
-- nonnegative factor t². Multiplying both sides of an inequality by a
-- nonnegative scalar preserves it (`Data.Integer.Properties.*-monoˡ-≤-nonNeg`)
-- and, when the scalar is strictly positive, that step is reversible
-- (`*-cancelˡ-≤-pos`). t² is strictly positive exactly when t ≠ 0, so for
-- nonzero t the tolerance predicate transports in both directions:
--   Within-rescale : t ≢ 0 → (Within P u v ⇔ Within (rescale t P) u v)
-- This is the natural reading of "transport Within u v under nonzero
-- integer rescaling in both directions": an equivalence, not a one-sided
-- implication, because rescaling by a nonzero t multiplies both the
-- numerator (suc v)² · energy L and the denominator u² · energy Y of the
-- tolerance ratio by the same positive factor t², leaving the ratio's
-- comparison to 1 unchanged.
--
-- At t = 0, `rescale 0 P` is the trivial split `0 ∣ (0 − 0)` of the zero
-- matrix: every entry of A, C, L and Y′ = 0·Y collapses to 0, so
-- `Within u v (rescale 0 P)` holds unconditionally, for every u, v and
-- every P — including one for which `Within u v P` fails.
-- `Arithmetic.SplitToleranceScaleExample` exhibits such a P: reflection,
-- the implication `Within u v (rescale t P) → Within u v P`, is simply
-- false at t = 0, which is why the equivalence above needs t ≠ 0.
module Arithmetic.SplitToleranceScale where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Integer.Base
  using (ℤ; +_; +[1+_]; -[1+_]; 0ℤ; _≤_; _*_; NonNegative; Positive)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary.Negation using (contradiction)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix; _≋_; ·-cong)
open import Matrix.Trace R using (tr-cong)
open import Matrix.Frobenius R using (energy)
open import Integer.TwoError using (Split; module Split)
open import Arithmetic.SplitRescale using (rescale; L-scale)
open import Arithmetic.EnergyScale using (scale; energy-scale)

open Split

------------------------------------------------------------------------
-- Energy sees only the entries of a matrix, not the term that built it

-- energy is a congruence for entrywise equality: tr (A · A ᵀ) depends on A
-- only through the entries A i j, reused twice via Matrix.Base.·-cong and
-- once more via Matrix.Trace.tr-cong.
energy-cong : ∀ {m n} {A B : Matrix m n} → A ≋ B → energy A ≡ energy B
energy-cong {A = A} {B} e = tr-cong (·-cong e (λ i j → e j i))

------------------------------------------------------------------------
-- Energy of the rescaled low error and the rescaled matrix

-- The derived low error of rescale t P is, entrywise, the scaled low error
-- of P (`Arithmetic.SplitRescale.L-scale`), so their energies agree up to
-- the factor t² (`Arithmetic.EnergyScale.energy-scale`).
energy-L-rescale : ∀ {m n d} {Y : Matrix m n} (t : ℤ) (P : Split d Y) →
  energy (L (rescale t P)) ≡ (t * t) * energy (L P)
energy-L-rescale t P =
  trans (energy-cong (λ i j → L-scale t P i j)) (energy-scale t (L P))

-- energy of the rescaled matrix t·Y is t² · energy Y: the rescaled matrix
-- λ i j → t · Y i j is exactly Arithmetic.EnergyScale.scale t Y, so this is
-- energy-scale itself.
energy-Y-rescale : ∀ {m n} {Y : Matrix m n} (t : ℤ) →
  energy (λ i j → t * Y i j) ≡ (t * t) * energy Y
energy-Y-rescale {Y = Y} t = energy-scale t Y

------------------------------------------------------------------------
-- t² is strictly positive exactly when t ≠ 0

private
  square-nonNeg : ∀ t → NonNegative (t * t)
  square-nonNeg (+ N.zero) = _
  square-nonNeg +[1+ n ] = _
  square-nonNeg -[1+ n ] = _

  square-pos : ∀ t → t ≢ 0ℤ → Positive (t * t)
  square-pos (+ N.zero) t≢0 = contradiction refl t≢0
  square-pos +[1+ n ] _ = _
  square-pos -[1+ n ] _ = _

  -- a · (k · x) ≡ k · (a · x), the ring identity letting the common factor
  -- t² (playing the role of a) commute past the fixed tolerance weight k.
  swap : ∀ a k x → a * (k * x) ≡ k * (a * x)
  swap = solve-∀

------------------------------------------------------------------------
-- Within transports both ways across rescaling by a nonzero t

-- Within u v holds for P exactly when it holds for rescale t P, for any
-- nonzero integer t: both sides of the defining inequality scale by the
-- same positive factor t².
Within-rescale : ∀ {m n d u v} {Y : Matrix m n} (t : ℤ) → t ≢ 0ℤ → (P : Split d Y) →
  Within P u v ⇔ Within (rescale t P) u v
Within-rescale {u = u} {v} {Y} t t≢0 P = mk⇔ to from
  where
  open Z.≤-Reasoning

  k1 k2 tt : ℤ
  k1 = + (suc v N.* suc v)
  k2 = + (u N.* u)
  tt = t * t

  eL : energy (L (rescale t P)) ≡ tt * energy (L P)
  eL = energy-L-rescale t P

  eY : energy (λ i j → t * Y i j) ≡ tt * energy Y
  eY = energy-Y-rescale {Y = Y} t

  to : Within P u v → Within (rescale t P) u v
  to h = begin
    k1 * energy (L (rescale t P))      ≡⟨ cong (k1 *_) eL ⟩
    k1 * (tt * energy (L P))           ≡⟨ swap k1 tt (energy (L P)) ⟩
    tt * (k1 * energy (L P))           ≤⟨ Z.*-monoˡ-≤-nonNeg tt {{square-nonNeg t}} h ⟩
    tt * (k2 * energy Y)               ≡⟨ swap tt k2 (energy Y) ⟩
    k2 * (tt * energy Y)               ≡⟨ cong (k2 *_) eY ⟨
    k2 * energy (λ i j → t * Y i j)    ∎

  from : Within (rescale t P) u v → Within P u v
  from h′ = Z.*-cancelˡ-≤-pos (k1 * energy (L P)) (k2 * energy Y) tt {{square-pos t t≢0}} step
    where
    step : tt * (k1 * energy (L P)) ≤ tt * (k2 * energy Y)
    step = begin
      tt * (k1 * energy (L P))           ≡⟨ swap tt k1 (energy (L P)) ⟩
      k1 * (tt * energy (L P))           ≡⟨ cong (k1 *_) eL ⟨
      k1 * energy (L (rescale t P))      ≤⟨ h′ ⟩
      k2 * energy (λ i j → t * Y i j)    ≡⟨ cong (k2 *_) eY ⟩
      k2 * (tt * energy Y)               ≡⟨ swap tt k2 (energy Y) ⟨
      tt * (k2 * energy Y)               ∎
