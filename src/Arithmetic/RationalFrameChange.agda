{-# OPTIONS --safe --without-K #-}
-- Frame-change valuation of full-block minors (task D14, signed score and unit frames).
--
-- Setting. Row frames Er a and column frames Ec b are 2 × 2 rational matrices with nonzero determinant.
-- The lift uses row frames Gr a and column frames Ec b, where det (Gr a) · det (Er a) = 1. For a frame
-- change Gr = Er⁻¹ this holds; the score depends only on the determinants.
-- Results.
--   (F1) `inv-val`: if x · y = 1 and x, y ≠ 0, then v_p(x) = − v_p(y).
--   (F2) `frame-change-score`: v_p(det minorW) = − Σ_a v_p(det Er(i a)) + Σ_b v_p(det Ec(j b)) + 2 v_p(det V_ij).
--   (F3) `unit-frame-score`: if v_p(det Er a) = 0 and v_p(det Ec b) = 0 for all a, b, then v_p(det minorW) = 2 v_p(det V_ij).
-- Proof. (F1) by `vℚ-*` and `vℚ-one`. (F2) by `full-minor-score` and (F1) row by row. (F3) from (F2).
open import Data.Nat.Base using (ℕ)
module Arithmetic.RationalFrameChange (q : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Nat.Primality using (Prime)
open import NumberTheory.Valuation q using (p)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base using (ℤ; 0ℤ)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base using (ℚ; _*_; 0ℚ; 1ℚ)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ℚP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ℚP.+-*-commutativeRing using (det)
open import Arithmetic.RationalValuation q using (vℚ; vℚ-*; vℚ-cong; vℚ-one; xy≢0)
open import Arithmetic.RationalFrameMinor using (minorW)
open import Arithmetic.RationalFrameValuation q using (Sum; full-minor-score)

------------------------------------------------------------------------
-- Integer and rational helpers

cancel-sum : ∀ a b → a ≡ (a ℤ.+ b) ℤ.+ ℤ.-_ b
cancel-sum = solve-∀

neg-add : ∀ a b → ℤ.-_ (a ℤ.+ b) ≡ ℤ.-_ a ℤ.+ ℤ.-_ b
neg-add = solve-∀

-- a + b = 0 implies a = −b.
neg-of-sum0 : ∀ a b → a ℤ.+ b ≡ 0ℤ → a ≡ ℤ.-_ b
neg-of-sum0 a b e = trans (cancel-sum a b) (trans (cong (λ t → t ℤ.+ ℤ.-_ b) e) (ℤP.+-identityˡ (ℤ.-_ b)))

1ℚ≢0 : 1ℚ ≢ 0ℚ
1ℚ≢0 ()

-- x · y = 1 forces x ≠ 0.
inv-nz : ∀ x y → x * y ≡ 1ℚ → x ≢ 0ℚ
inv-nz x y e h = 1ℚ≢0 (trans (sym e) (trans (cong (_* y) h) (ℚP.*-zeroˡ y)))

------------------------------------------------------------------------
-- Sums

Sum-neg : ∀ r (f : Fin r → ℤ.ℤ) → Sum r (λ a → ℤ.-_ (f a)) ≡ ℤ.-_ (Sum r f)
Sum-neg zero f = refl
Sum-neg (suc r) f = trans (cong (ℤ._+_ (ℤ.-_ (f Fin.zero))) (Sum-neg r (λ a → f (Fin.suc a))))
  (sym (neg-add (f Fin.zero) (Sum r (λ a → f (Fin.suc a)))))

Sum-zero : ∀ r → Sum r (λ _ → 0ℤ) ≡ 0ℤ
Sum-zero zero = refl
Sum-zero (suc r) = trans (ℤP.+-identityˡ (Sum r (λ _ → 0ℤ))) (Sum-zero r)

Sum-cong : ∀ r (f g : Fin r → ℤ.ℤ) → (∀ a → f a ≡ g a) → Sum r f ≡ Sum r g
Sum-cong zero f g e = refl
Sum-cong (suc r) f g e = cong₂ ℤ._+_ (e Fin.zero)
  (Sum-cong r (λ a → f (Fin.suc a)) (λ a → g (Fin.suc a)) (λ a → e (Fin.suc a)))

------------------------------------------------------------------------
-- (F1) Inverse frames have opposite valuations

inv-val : Prime p → ∀ {x y} (ex : x * y ≡ 1ℚ) (nzx : x ≢ 0ℚ) (nzy : y ≢ 0ℚ) →
  vℚ x nzx ≡ ℤ.-_ (vℚ y nzy)
inv-val pp {x} {y} ex nzx nzy = neg-of-sum0 (vℚ x nzx) (vℚ y nzy) sum0
  where
    sum0 : vℚ x nzx ℤ.+ vℚ y nzy ≡ 0ℤ
    sum0 = trans (sym (vℚ-* pp nzx nzy)) (trans (vℚ-cong ex (xy≢0 x y nzx nzy) 1ℚ≢0) (vℚ-one 1ℚ≢0))

------------------------------------------------------------------------
-- (F2) Signed score

frame-change-score : Prime p → ∀ {m m′ r} (V : Matrix m m′)
  (Er : Fin m → Matrix 2 2) (Gr : Fin m → Matrix 2 2) (Ec : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  (nzEr : ∀ a → det (Er a) ≢ 0ℚ) → (nzEc : ∀ b → det (Ec b) ≢ 0ℚ) →
  (invR : ∀ a → det (Gr a) * det (Er a) ≡ 1ℚ) →
  (nzV : det (λ a b → V (i a) (j b)) ≢ 0ℚ) →
  .(nzM : det (minorW V Gr Ec i j) ≢ 0ℚ) →
  vℚ (det (minorW V Gr Ec i j)) nzM ≡
    (ℤ.-_ (Sum r (λ a → vℚ (det (Er (i a))) (nzEr (i a)))) ℤ.+ Sum r (λ b → vℚ (det (Ec (j b))) (nzEc (j b))))
    ℤ.+ (vℚ (det (λ a b → V (i a) (j b))) nzV ℤ.+ vℚ (det (λ a b → V (i a) (j b))) nzV)
frame-change-score pp {r = r} V Er Gr Ec i j nzEr nzEc invR nzV nzM =
  trans (full-minor-score pp V Gr Ec i j nzG (λ b → nzEc (j b)) nzV nzM)
  (cong₂ ℤ._+_ (cong₂ ℤ._+_ rows refl) refl)
  where
    nzG : ∀ a → det (Gr (i a)) ≢ 0ℚ
    nzG a = inv-nz (det (Gr (i a))) (det (Er (i a))) (invR (i a))
    rows : Sum r (λ a → vℚ (det (Gr (i a))) (nzG a))
           ≡ ℤ.-_ (Sum r (λ a → vℚ (det (Er (i a))) (nzEr (i a))))
    rows = trans (Sum-cong r _ _ (λ a → inv-val pp (invR (i a)) (nzG a) (nzEr (i a))))
                 (Sum-neg r (λ a → vℚ (det (Er (i a))) (nzEr (i a))))

------------------------------------------------------------------------
-- (F3) Unit frames: the score is unchanged

unit-frame-score : Prime p → ∀ {m m′ r} (V : Matrix m m′)
  (Er : Fin m → Matrix 2 2) (Gr : Fin m → Matrix 2 2) (Ec : Fin m′ → Matrix 2 2)
  (i : Fin r → Fin m) (j : Fin r → Fin m′) →
  (nzEr : ∀ a → det (Er a) ≢ 0ℚ) → (nzEc : ∀ b → det (Ec b) ≢ 0ℚ) →
  (invR : ∀ a → det (Gr a) * det (Er a) ≡ 1ℚ) →
  (unitR : ∀ a → vℚ (det (Er a)) (nzEr a) ≡ 0ℤ) →
  (unitC : ∀ b → vℚ (det (Ec b)) (nzEc b) ≡ 0ℤ) →
  (nzV : det (λ a b → V (i a) (j b)) ≢ 0ℚ) →
  .(nzM : det (minorW V Gr Ec i j) ≢ 0ℚ) →
  vℚ (det (minorW V Gr Ec i j)) nzM ≡ vℚ (det (λ a b → V (i a) (j b))) nzV ℤ.+ vℚ (det (λ a b → V (i a) (j b))) nzV
unit-frame-score pp {r = r} V Er Gr Ec i j nzEr nzEc invR unitR unitC nzV nzM =
  trans (frame-change-score pp V Er Gr Ec i j nzEr nzEc invR nzV nzM)
  (trans (cong₂ ℤ._+_ (cong₂ ℤ._+_ (cong ℤ.-_ rowZ) colZ) refl)
         (ℤP.+-identityˡ (vℚ (det (λ a b → V (i a) (j b))) nzV ℤ.+ vℚ (det (λ a b → V (i a) (j b))) nzV)))
  where
    rowZ : Sum r (λ a → vℚ (det (Er (i a))) (nzEr (i a))) ≡ 0ℤ
    rowZ = trans (Sum-cong r _ (λ _ → 0ℤ) (λ a → unitR (i a))) (Sum-zero r)
    colZ : Sum r (λ b → vℚ (det (Ec (j b))) (nzEc (j b))) ≡ 0ℤ
    colZ = trans (Sum-cong r _ (λ _ → 0ℤ) (λ b → unitC (j b))) (Sum-zero r)
