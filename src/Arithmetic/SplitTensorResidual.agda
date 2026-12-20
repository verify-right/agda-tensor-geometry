{-# OPTIONS --safe --without-K #-}
-- The two errors of a Kronecker product of two-error splits.
--
-- A split P : Split d Y of an integer matrix Y stores an approximation A and
-- a corrected approximation C with d ∣ (C − A) entrywise; its high error is
-- G = C − A and its low error is L = Y − C (`Integer.TwoError`). For splits
-- P : Split d Y and Q : Split d Z, `Integer.TwoError.tensor P Q` splits Y ⊗ Z
-- with approximations A P ⊗ A Q and C P ⊗ C Q. Results, at every entry:
--
--   `⊗-difference`  X ⊗ W − X′ ⊗ W′ = (X − X′) ⊗ W + X′ ⊗ (W − W′);
--   `tensor-L`      L (tensor P Q) = L P ⊗ Z + C P ⊗ L Q;
--   `tensor-G`      G (tensor P Q) = G P ⊗ C Q + A P ⊗ G Q;
--   `tensor-L-entry`, `tensor-G-entry`  the same at the paired coordinates
--                   (combine i k, combine j l), as products of entries.
--
-- Proof. Both errors are differences of two Kronecker products. Every entry of
-- X ⊗ W is a product of one entry of X and one entry of W, so the scalar
-- identity x w − x′ w′ = (x − x′) w + x′ (w − w′) proves `⊗-difference`.
-- Taking (X, X′, W, W′) = (Y, C P, Z, C Q) gives `tensor-L`, and
-- (C P, A P, C Q, A Q) gives `tensor-G`. The identity is the one used in
-- `Integer.TwoError.tensor` to show d ∣ (C P ⊗ C Q − A P ⊗ A Q).
--
-- Each formula has exactly two terms; no term L P ⊗ L Q appears. Expanding
-- Y ⊗ Z with Y = C P + L P and Z = C Q + L Q gives
--   L (tensor P Q) = L P ⊗ C Q + C P ⊗ L Q + L P ⊗ L Q,
-- and L P ⊗ C Q + L P ⊗ L Q = L P ⊗ Z. Dropping the cross term L P ⊗ L Q
-- gives a false formula (`Arithmetic.SplitTensorResidualExample`).
--
-- Context. "Arithmetic tensor geometry" (OpenAI, December 11, 2026 edition)
-- writes Y^{⊗n} = Zₙ + Gₙ + Lₙ with a high error Gₙ divisible by a power of
-- two and a low error Lₙ of small Frobenius norm:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
-- `Integer.TwoError.amplify P (k + 1)` is `tensor P (amplify P k)`, so
-- `tensor-L` is the recursion L (amplify P (k + 1)) = L P ⊗ Y^{⊗k} +
-- C P ⊗ L (amplify P k) for the low error of a tensor power.
--
-- Scope. These are exact identities. They do not bound the energy of the new
-- low error and do not transport `Within`.
module Arithmetic.SplitTensorResidual where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong₂)
open import Integer.TwoError using (Split; tensor; module Split)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing
open import Matrix.Kronecker R using (Matrix; _⊗_; entry)
open Split

------------------------------------------------------------------------
-- The product rule for a difference of Kronecker products

private
  product-difference : ∀ x x′ w w′ → x * w - x′ * w′ ≡ (x - x′) * w + x′ * (w - w′)
  product-difference = solve-∀

⊗-difference : ∀ {m n p q} (X X′ : Matrix m n) (W W′ : Matrix p q) x y →
  (X ⊗ W) x y - (X′ ⊗ W′) x y ≡
  ((λ i j → X i j - X′ i j) ⊗ W) x y + (X′ ⊗ (λ k l → W k l - W′ k l)) x y
⊗-difference {m} {n} {p} {q} X X′ W W′ x y = product-difference (X u v) (X′ u v) (W k l) (W′ k l)
  where
  u = proj₁ (remQuot {m} p x)
  k = proj₂ (remQuot {m} p x)
  v = proj₁ (remQuot {n} q y)
  l = proj₂ (remQuot {n} q y)

------------------------------------------------------------------------
-- The two errors of `tensor`

module _ {m n p q d} {Y : Matrix m n} {Z : Matrix p q} (P : Split d Y) (Q : Split d Z) where

  tensor-L : ∀ x y → L (tensor P Q) x y ≡ (L P ⊗ Z) x y + (C P ⊗ L Q) x y
  tensor-L = ⊗-difference Y (C P) Z (C Q)

  tensor-G : ∀ x y → G (tensor P Q) x y ≡ (G P ⊗ C Q) x y + (A P ⊗ G Q) x y
  tensor-G = ⊗-difference (C P) (A P) (C Q) (A Q)

  tensor-L-entry : ∀ i j k l →
    L (tensor P Q) (combine i k) (combine j l) ≡ L P i j * Z k l + C P i j * L Q k l
  tensor-L-entry i j k l = trans (tensor-L (combine i k) (combine j l))
    (cong₂ _+_ (entry (L P) Z i j k l) (entry (C P) (L Q) i j k l))

  tensor-G-entry : ∀ i j k l →
    G (tensor P Q) (combine i k) (combine j l) ≡ G P i j * C Q k l + A P i j * G Q k l
  tensor-G-entry i j k l = trans (tensor-G (combine i k) (combine j l))
    (cong₂ _+_ (entry (G P) (C Q) i j k l) (entry (A P) (G Q) i j k l))
