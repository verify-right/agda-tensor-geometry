{-# OPTIONS --safe --without-K #-}
-- Positive powers of the paired target are nonzero at a matched index.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- This is nonvanishing of powers of U, not the five-leg contraction.
--
-- `SquarePairedTarget.one` is the entry 1# at a fully matched index.
-- Assume 1# ≉ 0#, and that a product is zero only when a factor is.
-- `NonzeroTensorPower.Powers.powered` then gives a nonzero entry of every
-- positive legwise power, at the index that repeats that match.
-- The zeroth power is the constant tensor 1 and is not claimed nonzero.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Sum.Base using (_⊎_)
module Arithmetic.SquareTargetAlive {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _*_; _≉_; sym; trans; semiring))
  (one≉zero : 1# ≉ 0#)
  (split : ∀ x y → x * y ≈ 0# → (x ≈ 0#) ⊎ (y ≈ 0#))
  where

open import Data.Fin.Base using (Fin; combine)
open import Data.List.Base using (map)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
open import Tensor.Finite R using (Index)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops R using (power)
open import Arithmetic.SquarePairedTarget semiring using (U; one; output)
open import Arithmetic.NonzeroTensorPower R using (module Powers)
open Powers split using (powered; present)

-- The fully matched output index of `one`.
matched : ∀ {q} (a α b β : Fin q) (o : Fin 1) → Index (output q)
matched a α b β o =
  combine a α , combine a α , combine b β , combine b β , o , tt

-- That entry is 1#, so 1# ≉ 0# makes it nonzero.
entry : ∀ {q} (a α b β : Fin q) (o : Fin 1) →
  ¬ (U {q} (matched a α b β o) ≈ 0#)
entry a α b β o eq = one≉zero (trans (sym (one a α b β o)) eq)

-- Positive powers stay nonzero at the repeated matched index.
alive : ∀ {q} (a α b β : Fin q) (o : Fin 1) (k : ℕ) →
  Σ (Index (map (_^ suc k) (output q)))
    (λ j → ¬ (power (U {q}) (suc k) j ≈ 0#))
alive {q} a α b β o k =
  powered (U {q}) (matched a α b β o) (entry a α b β o) k

-- No positive power is the zero tensor.
nonzero : ∀ {q} (a α b β : Fin q) (o : Fin 1) (k : ℕ) →
  ¬ IsZero (power (U {q}) (suc k))
nonzero a α b β o k = present (alive a α b β o k)
