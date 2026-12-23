{-# OPTIONS --safe --without-K #-}
-- Fixing the first coordinate of the Boolean cube over ℚ (CUBE-RES).
--
-- * A multilinear polynomial restricts to one of no larger degree.
-- * An affine form restricts to an affine form; edges of the remaining
--   cube are sliced by the restriction exactly when they are sliced by
--   the original form.
-- * Parity is not the sign of an affine form on a 2-dimensional cube:
--   ℓ(00) + ℓ(11) = ℓ(10) + ℓ(01), whereas strict opposite signs on the
--   two diagonals give opposite signs to the two sides.
-- Fixing several coordinates iterates the head restriction.
module Arithmetic.CubeRestrict where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _-_; _<_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.CubeSums
open import Arithmetic.CubeMultilinear
open import Arithmetic.CubeSlicing using (lin; ℓ; Sliced)
open import Arithmetic.CubeWalsh using (χ)
open import Arithmetic.CubeBasics using (Cube; flip)

------------------------------------------------------------------------
-- Polynomials

restrict : ∀ {n} → Bool → (Cube (suc n) → ℚ) → Cube n → ℚ
restrict b c S = c (false ∷ S) + ζk true b * c (true ∷ S)

restrict-eval : ∀ {n} b (c : Cube (suc n) → ℚ) (x : Cube n) →
  eval (restrict b c) x ≡ eval c (b ∷ x)
restrict-eval {n} b c x =
  trans (sumV-cong {n} (λ S → ring (mono S x) (c (false ∷ S)) (ζk true b) (c (true ∷ S))))
  (trans (sumV-add n (λ S → 1ℚ * mono S x * c (false ∷ S)) (λ S → ζk true b * mono S x * c (true ∷ S)))
         refl)
  where ring : ∀ m a z b′ → m * (a + z * b′) ≡ 1ℚ * m * a + z * m * b′
        ring = solve-∀

restrict-deg : ∀ {n} k b (c : Cube (suc n) → ℚ) → Deg≤ k c → Deg≤ k (restrict b c)
restrict-deg k b c deg S k<S =
  trans (cong₂ _+_ (deg (false ∷ S) k<S) (cong (ζk true b *_) (deg (true ∷ S) (ℕP.<-trans k<S (ℕP.n<1+n _)))))
        (trans (cong (0ℚ +_) (QP.*-zeroʳ (ζk true b))) (QP.+-identityˡ 0ℚ))

------------------------------------------------------------------------
-- Affine forms

-- ℓ_{w,c}(b ∷ x) = ℓ_{w′, c − b·w₀}(x)
restrict-w : ∀ {n} → Vec ℚ (suc n) → Vec ℚ n
restrict-w (_ ∷ w) = w

restrict-c : ∀ {n} → Bool → Vec ℚ (suc n) → ℚ → ℚ
restrict-c b (w ∷ _) c = c - (if b then w else 0ℚ)

restrict-ℓ : ∀ {n} b (w : Vec ℚ (suc n)) c (x : Cube n) →
  ℓ w c (b ∷ x) ≡ ℓ (restrict-w w) (restrict-c b w c) x
restrict-ℓ b (w₀ ∷ w) c x = ring (if b then w₀ else 0ℚ) (lin w x) c
  where ring : ∀ a L c → (a + L) - c ≡ L - (c - a)
        ring = solve-∀

-- An edge of the remaining cube is sliced by the restriction iff it is
-- sliced by the original form.
restrict-sliced : ∀ {n} b (w : Vec ℚ (suc n)) c (x : Cube n) (i : Fin n) →
  Sliced (restrict-w w) (restrict-c b w c) x i ≡ Sliced w c (b ∷ x) (suc i)
restrict-sliced b w c x i =
  cong (_< 0ℚ) (sym (cong₂ _*_ (restrict-ℓ b w c x) (restrict-ℓ b w c (flip i x))))

------------------------------------------------------------------------
-- Parity is not a threshold function on a square

private
  allOnes₂ : Cube 2
  allOnes₂ = true ∷ true ∷ []

  -- Σₓ χ(x)ℓ(x), expanded.
  ring₄ : ∀ w₀ w₁ c →
    ((1ℚ * (1ℚ * 1ℚ)) * ((0ℚ + (0ℚ + 0ℚ)) - c) + (1ℚ * ((- 1ℚ) * 1ℚ)) * ((0ℚ + (w₁ + 0ℚ)) - c))
    + (((- 1ℚ) * (1ℚ * 1ℚ)) * ((w₀ + (0ℚ + 0ℚ)) - c) + ((- 1ℚ) * ((- 1ℚ) * 1ℚ)) * ((w₀ + (w₁ + 0ℚ)) - c)) ≡ 0ℚ
  ring₄ = solve-∀

  expand : ∀ w₀ w₁ c → sumV (λ x → χ allOnes₂ x * ℓ (w₀ ∷ w₁ ∷ []) c x) ≡ 0ℚ
  expand = ring₄

-- No affine form on {0,1}² has the sign of χ_{11} = (−1)^{|x|} at every point.
parity-not-affine : ∀ w₀ w₁ c → (∀ x → 0ℚ < χ allOnes₂ x * ℓ (w₀ ∷ w₁ ∷ []) c x) → ⊥
parity-not-affine w₀ w₁ c h = QP.<-irrefl (sym (expand w₀ w₁ c)) (sumV-pos 2 h)
