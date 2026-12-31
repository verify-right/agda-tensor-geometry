{-# OPTIONS --safe --without-K #-}
-- p-adic valuation of full-block minors of a rational frame lift (task D14, score formula).
--
-- Setting (as in `Arithmetic.RationalFrameMinor`). V is a rational m × m′ matrix. G and H assign 2 × 2
-- rational frames to rows and columns. For block selections i : Fin r → Fin m and j : Fin r → Fin m′,
-- `minorW V G H i j` is the 2r × 2r full-block minor.
--
-- Result.
--   (S1) `Π-val`: v_p(Π_a f a) = Σ_a v_p(f a) for nonzero f a (ordered product Π of `RationalFrameMinor`).
--   (S2) `full-minor-score`: if det G(i a), det H(j b) and det V_ij are nonzero, then
--          v_p(det minorW) = Σ_a v_p(det G(i a)) + Σ_b v_p(det H(j b)) + 2 v_p(det V_ij).
-- Proof of (S2). `RationalFrameMinor.full-minor-det-Π` gives det minorW = (Π det G · Π det H) · (det V_ij)²;
-- `vℚ-*` splits the valuation of the product, and (S1) expands the two ordered products.
-- `Sum` is the ordered sum over Fin r (Sum zero = 0, Sum (suc r) f = f 0 + Sum r (f ∘ suc)).
-- Only ℚ is treated, for the prime p = q + 2 of `Arithmetic.RationalValuation`.
open import Data.Nat.Base using (ℕ)
module Arithmetic.RationalFrameValuation (q : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Nat.Primality using (Prime)
open import NumberTheory.Valuation q using (p)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base using (ℤ; 0ℤ)
import Data.Integer.Base as ℤ
open import Data.Rational.Base using (ℚ; _*_; 0ℚ; 1ℚ)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Matrix.Base (CommutativeRing.semiring ℚP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ℚP.+-*-commutativeRing using (det)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring ℚP.+-*-commutativeRing) using (_^_)
open import Arithmetic.RationalValuation q using (vℚ; vℚ-*; vℚ-cong; vℚ-one; xy≢0)
open import Arithmetic.RationalFrameMinor using (minorW; Π; full-minor-det-Π)

------------------------------------------------------------------------
-- Ordered sums over Fin r

Sum : ∀ r → (Fin r → ℤ.ℤ) → ℤ.ℤ
Sum zero f = 0ℤ
Sum (suc r) f = f Fin.zero ℤ.+ Sum r (λ a → f (Fin.suc a))

------------------------------------------------------------------------
-- (S1) Valuation of an ordered product

Π-nz : ∀ r (f : Fin r → ℚ) → (∀ a → f a ≢ 0ℚ) → Π r f ≢ 0ℚ
Π-nz zero f nz = λ ()
Π-nz (suc r) f nz = xy≢0 (f Fin.zero) (Π r (λ a → f (Fin.suc a)))
  (nz Fin.zero) (Π-nz r (λ a → f (Fin.suc a)) (λ a → nz (Fin.suc a)))

Π-val : Prime p → ∀ r (f : Fin r → ℚ) (nz : ∀ a → f a ≢ 0ℚ) →
  vℚ (Π r f) (Π-nz r f nz) ≡ Sum r (λ a → vℚ (f a) (nz a))
Π-val pp zero f nz = vℚ-one (Π-nz zero f nz)
Π-val pp (suc r) f nz = trans (vℚ-* pp (nz Fin.zero) (Π-nz r (λ a → f (Fin.suc a)) (λ a → nz (Fin.suc a))))
  (cong (ℤ._+_ (vℚ (f Fin.zero) (nz Fin.zero))) (Π-val pp r (λ a → f (Fin.suc a)) (λ a → nz (Fin.suc a))))

------------------------------------------------------------------------
-- (S2) Score of a full-block minor

sq : ∀ d → d ^ 2 ≡ d * d
sq d = cong (d *_) (ℚP.*-identityʳ d)

full-minor-score : ∀ {m m′ r} → Prime p → (V : Matrix m m′) (G : Fin m → Matrix 2 2) (H : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  (nzG : ∀ a → det (G (i a)) ≢ 0ℚ) → (nzH : ∀ b → det (H (j b)) ≢ 0ℚ) →
  (nzV : det (λ a b → V (i a) (j b)) ≢ 0ℚ) →
  .(nzM : det (minorW V G H i j) ≢ 0ℚ) →
  vℚ (det (minorW V G H i j)) nzM ≡
    (Sum r (λ a → vℚ (det (G (i a))) (nzG a)) ℤ.+ Sum r (λ b → vℚ (det (H (j b))) (nzH b)))
    ℤ.+ (vℚ (det (λ a b → V (i a) (j b))) nzV ℤ.+ vℚ (det (λ a b → V (i a) (j b))) nzV)
full-minor-score {r = r} pp V G H i j nzG nzH nzV nzM =
  trans (vℚ-cong (full-minor-det-Π V G H i j) nzM full-nz)
  (trans (vℚ-* pp PP-nz d2-nz)
  (trans (cong₂ ℤ._+_ (vℚ-* pp Pg-nz Ph-nz)
                     (trans (vℚ-cong (sq d) d2-nz dd-nz) (vℚ-* pp nzV nzV)))
  (cong₂ ℤ._+_ (cong₂ ℤ._+_ (Π-val pp r (λ a → det (G (i a))) nzG)
                             (Π-val pp r (λ b → det (H (j b))) nzH)) refl)))
  where
    d = det (λ a b → V (i a) (j b))
    Pg = Π r (λ a → det (G (i a)))
    Ph = Π r (λ b → det (H (j b)))
    Pg-nz = Π-nz r (λ a → det (G (i a))) nzG
    Ph-nz = Π-nz r (λ b → det (H (j b))) nzH
    PP-nz = xy≢0 Pg Ph Pg-nz Ph-nz
    dd-nz = xy≢0 d d nzV nzV
    d2-nz : d ^ 2 ≢ 0ℚ
    d2-nz h = dd-nz (trans (sym (sq d)) h)
    full-nz = xy≢0 (Pg * Ph) (d ^ 2) PP-nz d2-nz
