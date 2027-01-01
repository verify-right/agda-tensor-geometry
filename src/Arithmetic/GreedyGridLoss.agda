{-# OPTIONS --safe --without-K #-}
-- Geometric-grid transfer of the top-minor loss.
--
-- Setting as in `Arithmetic.GreedyTopMinor`: greedy grades g of an integer matrix with column scores,
-- local profile λ_{q,j} at the place q and penalty t. F and slope are the grid functions of
-- `Arithmetic.SignedProfileGrid.Window B d H`, a convex increasing function on [−H, H] with
-- F y − F x ≥ slope(x)·(y − x).
-- Results, for k ≤ r with g_j and λ_{q,j} in [−H, H] for j < k, and |g_0| ≤ H:
--   `grid-loss`:   Σ_{j<k} F(g_j) − Σ_{j<k} F(λ_{q,j}) ≤ slope(g_0) · Σ_{j<k}(g_j − λ_{q,j});
--   `grid-budget`: the same is ≤ slope(g_0) · t·v_q(Δ) for every nonzero k-minor Δ of maximal column score.
-- This is the discrete form of (e^{αγ} − e^{αλ})/α ≤ (γ − λ)e^{αγ}; the valuation penalty t and the grid
-- scale (B, d) stay independent. Proof: the support inequality at g_j, slope(g_j) ≤ slope(g_0) because the
-- grades decrease, λ_j ≤ g_j (`LocalMinorGrades.Local.bounded`), and `GreedyTopMinor.loss-upper`.
-- No concavity of λ is used.
module Arithmetic.GreedyGridLoss where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -_; _+_; _-_; _*_; _≤_; 0ℤ; nonNegative)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong)
open import Finite.SumZ using (sumZ; sumZ-sub; sumZ-scale)
open import Finite.SumZOrder using (sumZ-mono)
open import Matrix.Base Z.+-*-semiring using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Arithmetic.PrimeLogLedger using (ord)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.GreedyGrades using (Grades)
open import Arithmetic.LocalMinorGrades using (module Local)
open import Arithmetic.GreedyTopMinor using (loss; loss-lower; loss-upper)
open import Arithmetic.SignedProfileGrid using (module Window)

private
  flip-support : ∀ a x y Fx Fy → a * (y - x) ≤ Fy - Fx → Fx - Fy ≤ a * (x - y)
  flip-support a x y Fx Fy h = Z.≤-trans (Z.≤-reflexive (e₁ Fx Fy)) (Z.≤-trans (Z.neg-mono-≤ h) (Z.≤-reflexive (e₂ a x y)))
    where
    e₁ : ∀ Fx Fy → Fx - Fy ≡ - (Fy - Fx)
    e₁ = solve-∀
    e₂ : ∀ a x y → - (a * (y - x)) ≡ a * (x - y)
    e₂ = solve-∀

module _ {m n r : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (G : Grades A x r) (t : ℕ) (B d H : ℕ) where
  open Grades G using (g; desc)
  open Window B d H using (F; slope; slope-nonneg; slope-mono; support)

  private
    top : ∀ j → j <ₙ r → g j ≤ g 0
    top zero _ = Z.≤-refl
    top (suc j) h = Z.≤-trans (desc j h) (top j (N.<-trans (N.n<1+n j) h))

  grid-loss : ∀ q k → k ≤ₙ r → ∣ g 0 ∣ ≤ₙ H →
    (∀ j → j <ₙ k → ∣ g j ∣ ≤ₙ H) → (∀ j → j <ₙ k → ∣ Local.grade A x G q t j ∣ ≤ₙ H) →
    sumZ k (λ j → F (g j)) - sumZ k (λ j → F (Local.grade A x G q t j)) ≤ slope (g 0) * loss A x G t q k
  grid-loss q k le h0 gu lu =
    Z.≤-trans (Z.≤-reflexive (sym (sumZ-sub k (λ j → F (g j)) (λ j → F (l j))))) (Z.≤-trans (sumZ-mono k term)
      (Z.≤-reflexive (trans (sumZ-scale k (slope (g 0)) (λ j → g j - l j))
        (cong (slope (g 0) *_) (sumZ-sub k g l)))))
    where
    l = Local.grade A x G q t
    term : ∀ j → j <ₙ k → F (g j) - F (l j) ≤ slope (g 0) * (g j - l j)
    term j jk = Z.≤-trans (flip-support (slope (g j)) (g j) (l j) (F (g j)) (F (l j)) (support (g j) (l j) (gu j jk) (lu j jk)))
      (Z.*-monoʳ-≤-nonNeg (g j - l j) {{nonNegative (Z.i≤j⇒0≤j-i (Local.bounded A x G q t j jr))}}
        (slope-mono (g j) (g 0) (gu j jk) h0 (top j jr)))
      where jr = N.<-≤-trans jk le

  grid-budget : ∀ q k → k ≤ₙ r → ∣ g 0 ∣ ≤ₙ H →
    (∀ j → j <ₙ k → ∣ g j ∣ ≤ₙ H) → (∀ j → j <ₙ k → ∣ Local.grade A x G q t j ∣ ≤ₙ H) →
    ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ 0ℤ →
    wsum (λ b → x (J b)) ≡ sumZ k g →
    sumZ k (λ j → F (g j)) - sumZ k (λ j → F (Local.grade A x G q t j)) ≤
      slope (g 0) * + (t Data.Nat.Base.* ord q (det (λ a b → A (I a) (J b))))
  grid-budget q k le h0 gu lu I J ne e = Z.≤-trans (grid-loss q k le h0 gu lu)
    (Z.*-monoˡ-≤-nonNeg (slope (g 0)) {{nonNegative (slope-nonneg (g 0))}} (loss-upper A x G t q k le I J ne e))
