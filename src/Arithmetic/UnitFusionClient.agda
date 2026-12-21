{-# OPTIONS --safe --without-K #-}
-- The diagonal contraction as one wire rewrite, with a spectator factor.
--
-- UnitFusion.contracted writes Σᵢ Δ(i, x) Δ(i, y) ≈ Δ(x, y). As a Rewrite
-- of one branch, the left-hand side is that sum and the branch is the
-- fused unit. WireRewrite.substitute passes an arbitrary spectator through
-- the identity.
--
-- SquareWireSupply.restrictO sums the centre selector
-- P a b c d = δ(a,c) · δ(b,d) against a four-label weight. The summed
-- indices are two wire ends, and each factor is a product of identity
-- entries, not CopyRestriction.unit. PayloadSplit equates a concatenated
-- vector with a product of blocks. It has no coefficient sum. Neither
-- expression is a repeated contraction of Δ, so neither is rewritten.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.UnitFusionClient {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (_∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Matrix.Base semiring using (sum)
open import Tensor.Finite R using (Shape; Index)
open import Arithmetic.CopyRestriction R using (labels)
open import Arithmetic.UnitFusion R using (Δ; append; contracted)
open import Arithmetic.WireRewrite R using (Rewrite; substitute)

-- One branch: the shared-label sum is replaced by the fused unit.
fusion : ∀ q (xs ys : Shape) →
  Rewrite (Index (labels q xs) × Index (labels q ys)) 1
fusion q xs ys = record
  { lhs = λ { (x , y) →
      sum {q} (λ i → Δ q (q ∷ xs) (i , x) * Δ q (q ∷ ys) (i , y)) }
  ; term = λ _ → λ { (x , y) → Δ q (xs ++ ys) (append xs ys x y) }
  ; sound = λ { (x , y) → trans (contracted q xs ys x y) (sym (+-identityʳ _)) }
  }

-- A spectator F, summed over p assignments, passes through the contraction.
spectator : ∀ q xs ys p (F : Fin p → Carrier)
  (σ : Fin p → Index (labels q xs) × Index (labels q ys)) →
  sum {p} (λ j → F j * Rewrite.lhs (fusion q xs ys) (σ j)) ≈
  sum {1} (λ a → sum {p} (λ j → F j * Rewrite.term (fusion q xs ys) a (σ j)))
spectator q xs ys p F σ = substitute (fusion q xs ys) p F σ
