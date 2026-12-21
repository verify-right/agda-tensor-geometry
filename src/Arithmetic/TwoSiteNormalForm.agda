{-# OPTIONS --safe --without-K #-}
-- Two-leg normal form of a rank-factorized matrix.
--
-- A rectangular matrix X = U · V, with L a left inverse of U and R a
-- right inverse of V, is equivalent under tensor restriction to the
-- identity of size r:
--   Restricts X I    by the leg maps L and Rᵀ,
--   Restricts I X    by the leg maps U and Vᵀ.
-- `act` multiplies on the left by the first matrix and on the right by
-- the transpose of the second, which is the convention of
-- Tensor.Finite.act (one matrix per leg, output index on the left).
--
-- Eto, Proposition 5.5, the two-site factorization step.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
-- Elementary matrix algebra over a commutative semiring. Not a port.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TwoSiteNormalForm {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([] ; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Matrix.Base semiring
  using (Matrix; _·_; _≋_; _ᵀ; I; sum; sum-cong-≋; ∑-comm
        ; *-distribˡ-sum; *-distribʳ-sum; delta-left; delta-right)
import Tensor.Finite R as TF
open TF using (Tensor; act; _≈ᵗ_)
open import Tensor.Restriction R using (Restricts; restricts)

asTensor : ∀ {m n} → Matrix m n → Tensor (m ∷ n ∷ [])
asTensor A (i , j , tt) = A i j

idTensor : ∀ {r} → Tensor (r ∷ r ∷ [])
idTensor (i , j , tt) = I i j

module Factors {m n r : ℕ}
  (U : Matrix m r) (V : Matrix r n)
  (L : Matrix r m) (Rgt : Matrix n r)
  (leftInv  : L · U ≋ I)
  (rightInv : V · Rgt ≋ I) where

  X : Matrix m n
  X = U · V

  -- x · (y · z) ≈ y · (z · x), so a right factor can pass a left one.
  private
    cycle : ∀ x y z → x * (y * z) ≈ y * (z * x)
    cycle x y z = trans (sym (*-assoc x y z))
      (trans (*-cong (*-comm x y) refl)
        (trans (*-assoc y x z) (*-cong refl (*-comm x z))))

    row : ∀ j a → sum (λ b → (V ᵀ) j b * I a b) ≈ V a j
    row j a = trans (sum-cong-≋ (λ b → *-comm ((V ᵀ) j b) (I a b)))
      (delta-left a (λ b → (V ᵀ) j b))

    column : ∀ j a →
      sum (λ b → (Rgt ᵀ) j b * X a b) ≈ sum (λ c → U a c * (V · Rgt) c j)
    column j a =
      trans (sum-cong-≋ (λ b → *-distribˡ-sum ((Rgt ᵀ) j b) (λ c → U a c * V c b)))
        (trans (∑-comm (λ b c → (Rgt ᵀ) j b * (U a c * V c b)))
          (sum-cong-≋ (λ c →
            trans (sum-cong-≋ (λ b → cycle ((Rgt ᵀ) j b) (U a c) (V c b)))
              (sym (*-distribˡ-sum (U a c) (λ b → V c b * (Rgt ᵀ) j b))))))

    on-column : ∀ j a → sum (λ c → U a c * (V · Rgt) c j) ≈ U a j
    on-column j a =
      trans (sum-cong-≋ (λ c → *-cong refl (rightInv c j)))
        (delta-right j (λ c → U a c))

  -- I restricts to X. The leg maps are U and Vᵀ.
  from-identity : Restricts idTensor (asTensor X)
  from-identity = restricts (TF.Maps._∷_ U (TF.Maps._∷_ (V ᵀ) TF.Maps.[])) λ where
    (i , j , tt) →
      trans (sum-cong-≋ (λ a → *-cong refl (row j a)))
        (refl {x = (U · V) i j})

  -- X restricts to the rank-sized identity. The leg maps are L and Rᵀ.
  to-identity : Restricts (asTensor X) idTensor
  to-identity = restricts (TF.Maps._∷_ L (TF.Maps._∷_ (Rgt ᵀ) TF.Maps.[])) λ where
    (i , j , tt) →
      trans (sum-cong-≋ (λ a → *-cong refl (column j a)))
        (trans (sum-cong-≋ (λ a → *-cong refl (on-column j a)))
          (leftInv i j))
