{-# OPTIONS --safe --without-K #-}
-- A degenerate leg of a `Tensor.Finite.act` spine forces the zero tensor,
-- for every tensor acted on (not only the zero tensor, cf. `Tensor.Zero.act-zero`).
--
-- Two causes, each checked at the first leg and at a later leg:
--   * a zero matrix anywhere in the spine (`zero-head`, `zero-later`);
--   * a leg of input dimension 0 anywhere in the spine (`dim0-head`, `dim0-later`).
-- At a later leg the preceding sum collapses because every summand already
-- carries a zero factor, taken from the head case one leg down.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.VanishingLeg {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
open import Tensor.Zero R using (IsZero)
open import Data.List.Base using (_∷_)
open import Data.Nat.Base using (zero)
open import Data.Product.Base using (_,_)
import Matrix.Base semiring as M

------------------------------------------------------------------------
-- A zero matrix anywhere in the spine.

-- A zero matrix at the first leg.
zero-head : ∀ {d e ds es} (As : Maps es ds) (T : Tensor (d ∷ ds)) →
  IsZero (act (M.O {e} {d} ∷ As) T)
zero-head {d} As T (j , js) = trans
  (sum-cong-≋ {d} (λ i → zeroˡ (act As (tail-at T i) js)))
  (sum-zero d)

-- A zero matrix one leg further in, behind an arbitrary leading leg A.
zero-later : ∀ {d d' ds es e f} (A : M.Matrix e d) (As : Maps es ds) (T : Tensor (d ∷ d' ∷ ds)) →
  IsZero (act (A ∷ M.O {f} {d'} ∷ As) T)
zero-later {d} A As T (j , js) = trans
  (sum-cong-≋ {d} (λ i → trans (*-cong refl (zero-head As (tail-at T i) js)) (zeroʳ (A j i))))
  (sum-zero d)

------------------------------------------------------------------------
-- A leg of input dimension 0 anywhere in the spine, for an arbitrary
-- matrix at that leg, not only the zero matrix.

-- A dimension-0 leg at the head: the defining sum of `act` is then the
-- empty sum, which is 0# by the computation rule of `sum`.
dim0-head : ∀ {e ds es} (A : M.Matrix e zero) (As : Maps es ds) (T : Tensor (zero ∷ ds)) →
  IsZero (act (A ∷ As) T)
dim0-head A As T (j , js) = refl

-- A dimension-0 leg one leg further in, behind an arbitrary leading leg A.
dim0-later : ∀ {d ds es e f} (A : M.Matrix e d) (B : M.Matrix f zero) (As : Maps es ds)
  (T : Tensor (d ∷ zero ∷ ds)) → IsZero (act (A ∷ B ∷ As) T)
dim0-later {d} A B As T (j , js) = trans
  (sum-cong-≋ {d} (λ i → trans (*-cong refl (dim0-head B As (tail-at T i) js)) (zeroʳ (A j i))))
  (sum-zero d)
