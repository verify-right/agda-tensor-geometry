{-# OPTIONS --safe --without-K #-}

-- Torsion-freeness is inherited by function spaces.
--
-- If V is torsion-free, so is W = (X → V) with pointwise operations and pointwise
-- equality: ((n+1)·f) x = (n+1)·(f x) by induction on n, so (n+1)·f ≈ 0 gives
-- (n+1)·(f x) ≈ 0, hence f x ≈ 0 for every x.

module Arithmetic.TorsionFreeFunction where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Nat.Base using (ℕ; zero; suc)
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)

module _ {c ℓ} {X : Set} (V : AbelianGroup c ℓ) where
  private
    W = PW-Ab.abelianGroup X V
    module SV = Signed V
    module SW = Signed W

  -- multiples are computed pointwise
  rep-pointwise : ∀ n (f : X → AbelianGroup.Carrier V) x →
    AbelianGroup._≈_ V (SW.rep n f x) (SV.rep n (f x))
  rep-pointwise zero    f x = AbelianGroup.refl V
  rep-pointwise (suc n) f x =
    AbelianGroup.∙-cong V (AbelianGroup.refl V) (rep-pointwise n f x)

  torsionFree-function : TorsionFree V → TorsionFree W
  torsionFree-function tf n f z x =
    tf n (f x) (AbelianGroup.trans V (AbelianGroup.sym V (rep-pointwise (suc n) f x)) (z x))
