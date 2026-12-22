{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquarePairedTarget.U` as a legwise product of two disjoint identity tensors.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 . `SquarePairedTarget.U` on legs a, a′, b, b′, O is
--   U(x_a, x_a′, x_b, x_b′, _) = δ(x_a, x_a′) · δ(x_b, x_b′),
-- the two diagonal EPR pairs on Fin (q · q). Each factor lives on its own pair of legs and ignores the other:
--   pairₐ(x_a, x_a′, _, _, _) = δ(x_a, x_a′),  on shape (q·q) ∷ (q·q) ∷ 1 ∷ 1 ∷ 1 ∷ []
--   pairᵦ(_, _, x_b, x_b′, _) = δ(x_b, x_b′),  on shape 1 ∷ 1 ∷ (q·q) ∷ (q·q) ∷ 1 ∷ []
-- The inactive legs of each factor have dimension 1, so the two identities occupy disjoint vertex legs and
-- `pairₐ`, `pairᵦ` can be combined by the legwise Kronecker product `Tensor.Legwise.Ops.kron`, witnessed by the
-- pointwise `Zip _*_` relation on their shapes. The product shape is componentwise
--   ((q·q) · 1) ∷ ((q·q) · 1) ∷ (1 · (q·q)) ∷ (1 · (q·q)) ∷ (1 · 1) ∷ [].
-- At every index of that shape, `kron` unfolds, by `Tensor.Legwise.unpair`'s own computation on the
-- concrete `Zip` witness, exactly to the product of the two identity entries (`kron-entry`): no entry-level
-- reasoning about the semiring is needed, the two sides compute to the same term. Composing the first factor
-- of each leg with `Data.Fin.Base.quotient` or `remainder` at the trivial second factor 1 gives an index of
-- `SquarePairedTarget.output` (`transport`), and the transported entry is `U` (`transport-agrees`), again by
-- direct computation.
--
-- `SquareDiagonalPairs` does not build the restriction maps removing the inactive legs q²·1 and 1·q², or
-- prove `Restricts`; that is `Arithmetic.SquarePairProduct` (T3).
--
-- Elementary bookkeeping about `Tensor.Legwise.kron`; not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareDiagonalPairs {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; refl; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; quotient; remainder)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Tensor.Index using (Shape; Index)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (kron)
open import Matrix.Base semiring using (I)
open import Arithmetic.SquarePairedTarget semiring using (output; U)

------------------------------------------------------------------------
-- Two disjoint identity tensors, each carrying one EPR pair and a singleton at O.

pairShapeₐ : ℕ → Shape
pairShapeₐ q = (q · q) ∷ (q · q) ∷ 1 ∷ 1 ∷ 1 ∷ []

pairShapeᵦ : ℕ → Shape
pairShapeᵦ q = 1 ∷ 1 ∷ (q · q) ∷ (q · q) ∷ 1 ∷ []

pairₐ : ∀ q → Index (pairShapeₐ q) → Carrier
pairₐ q (xa , xa′ , _ , _ , _) = I xa xa′

pairᵦ : ∀ q → Index (pairShapeᵦ q) → Carrier
pairᵦ q (_ , _ , xb , xb′ , _) = I xb xb′

-- The legwise product shape, computed componentwise by `_·_`.
productShape : ℕ → Shape
productShape q = ((q · q) · 1) ∷ ((q · q) · 1) ∷ (1 · (q · q)) ∷ (1 · (q · q)) ∷ (1 · 1) ∷ []

zip-pairs : ∀ q → Zip _·_ (pairShapeₐ q) (pairShapeᵦ q) (productShape q)
zip-pairs q = leg (leg (leg (leg (leg end))))

------------------------------------------------------------------------
-- The entry equation: `kron` evaluates to the product of the two identity entries.

kron-entry : ∀ q (xa xa′ : Fin ((q · q) · 1)) (xb xb′ : Fin (1 · (q · q))) (o : Fin (1 · 1)) →
  kron (zip-pairs q) (pairₐ q) (pairᵦ q) (xa , xa′ , xb , xb′ , o , tt)
    ≈ I (quotient {q · q} 1 xa) (quotient {q · q} 1 xa′)
        * I (remainder {1} (q · q) xb) (remainder {1} (q · q) xb′)
kron-entry q xa xa′ xb xb′ o = refl

------------------------------------------------------------------------
-- Transport to an index of `SquarePairedTarget.output`, and the transported entry is `U`.

transport : ∀ q → Index (productShape q) → Index (output q)
transport q (xa , xa′ , xb , xb′ , rest) =
  quotient {q · q} 1 xa , quotient {q · q} 1 xa′ ,
  remainder {1} (q · q) xb , remainder {1} (q · q) xb′ , rest

transport-agrees : ∀ q (i : Index (productShape q)) →
  U {q} (transport q i) ≈ kron (zip-pairs q) (pairₐ q) (pairᵦ q) i
transport-agrees q (xa , xa′ , xb , xb′ , o) = refl
