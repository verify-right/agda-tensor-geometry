{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquarePairedTarget.U` as a legwise product of two q-letter paired targets, letting each of the
-- two output EPR pairs carry its own primary and secondary label on the alphabet Fin q, rather than the
-- single unsplit identity on Fin (q · q) used by `Arithmetic.SquareDiagonalPairs` (T1).
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 . `U` pairs the alphabet Fin q with itself, Fin (q · q),
-- and joins each vertex leg to its opposite by the identity on Fin (q · q),
--   U(x_a, x_a′, x_b, x_b′, _) = δ(x_a, x_a′) · δ(x_b, x_b′).
-- `Arithmetic.SquareWireDelta.I-combine` splits an identity entry on a paired alphabet into the two component
-- deltas, δ(combine a a′, combine c c′) ≈ δ(a,c) · δ(a′,c′). A q-letter paired target is exactly this
-- splitting pattern read as its own tensor, on four Fin q legs and a singleton at O,
--   letterTarget(y, y′, z, z′, _) = δ(y,y′) · δ(z,z′)                             (`letterTarget`).
-- Giving one copy its own index for the a-pair and a second copy its own index for the b-pair, and combining
-- the two primary and two secondary labels of each copy by `combine`, produces an index of `U`'s output
-- (`transport`). Applying `I-combine` to each copy shows the transported entry of `U` is the product of the
-- two copies' entries (`split`): `U` is the product of two q-letter paired targets, one on each pair's own
-- primary/secondary legs. Both copies are already fully indexed scalars at this point, so the "legwise
-- product" is ordinary multiplication in R; no `Tensor.Legwise` machinery is needed, unlike T1's combination
-- of two disjoint tensors on padded shapes.
--
-- Elementary bookkeeping about `combine` and `I-combine`; not a port of a formal source.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareDiagonalSplit {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; *-cong)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; combine)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Tensor.Index using (Shape; Index)
open import Matrix.Base R using (I)
open import Arithmetic.SquareWireDelta R using (I-combine)
open import Arithmetic.SquarePairedTarget R using (output; U)

------------------------------------------------------------------------
-- A q-letter paired target: the product of the two component deltas on Fin q.

letterShape : ℕ → Shape
letterShape q = q ∷ q ∷ q ∷ q ∷ 1 ∷ []

letterTarget : ∀ q → Index (letterShape q) → Carrier
letterTarget q (y , y′ , z , z′ , _) = I y y′ * I z z′

------------------------------------------------------------------------
-- Two copies, one for the a-pair and one for the b-pair.

splitIndex : ℕ → Set
splitIndex q = Index (letterShape q) × Index (letterShape q)

-- The singleton index transport: combine each copy's primary and secondary label into one output leg.
transport : ∀ q → splitIndex q → Index (output q)
transport q ((y , y′ , z , z′ , o) , (w , w′ , v , v′ , _)) =
  combine y z , combine y′ z′ , combine w v , combine w′ v′ , o

-- The transported entry of `U` is the product of the two copies' entries.
split : ∀ q (i : splitIndex q) →
  U {q} (transport q i) ≈ letterTarget q (proj₁ i) * letterTarget q (proj₂ i)
split q ((y , y′ , z , z′ , o) , (w , w′ , v , v′ , o′)) =
  *-cong (I-combine y y′ z z′) (I-combine w w′ v v′)
