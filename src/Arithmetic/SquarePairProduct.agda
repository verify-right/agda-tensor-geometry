{-# OPTIONS --safe --without-K #-}
-- Restricting `Arithmetic.SquareDiagonalPairs`'s legwise product back to `SquarePairedTarget.U`.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `SquareDiagonalPairs` builds the legwise product of two disjoint identity tensors, `pairₐ` on shape
--   (q·q) ∷ (q·q) ∷ 1 ∷ 1 ∷ 1 ∷ []
-- and `pairᵦ` on shape
--   1 ∷ 1 ∷ (q·q) ∷ (q·q) ∷ 1 ∷ [],
-- whose `kron` has componentwise shape `productShape q`, and transports every product index to an index of
-- `SquarePairedTarget.output` agreeing with `U` (`transport-agrees`). That transport removes a trivial unit
-- factor from each of the four vertex legs: `quotient 1` removes the `·1` carried by legs a, a′, and
-- `remainder (q·q)` removes the `1·` carried by legs b, b′ (`removeA`, `removeB`).
--
-- The embeddings in the other direction, `combine x zero` and `combine zero x`, insert that trivial factor
-- back (`embedA`, `embedB`). `Data.Fin.Properties.remQuot-combine` gives `removeA (embedA x) ≡ x` and
-- `removeB (embedB x) ≡ x`, so the embeddings supply a section of `transport` (`section`,
-- `section-transport`): every index of `output q` comes from a product index. `transport` itself already
-- sends every product index to an index of `output q`; no further map is needed for that direction. Together
-- with `transport-agrees` this gives the entry equation at an arbitrary index of `output q`
-- (`restricts-agrees`), reusing `transport-agrees` and `kron-entry` without reproving either.
--
-- At a fully matched index, `SquarePairedTarget.one` gives entry `1#`; assuming `1# ≉ 0#` (as
-- `SquareTargetAlive` does for powers of `U`), the corresponding product entry is nonzero for any positive
-- `q` (`entry`).
--
-- Elementary bookkeeping about `Tensor.Legwise.kron` and `Data.Fin.Base.combine`/`quotient`/`remainder`;
-- not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquarePairProduct {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _≉_; sym; trans; semiring))
  (one≉zero : 1# ≉ 0#)
  where

open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; zero; combine; quotient; remainder)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst)
open import Tensor.Index using (Index)
import Tensor.Legwise
open Tensor.Legwise.Ops R using (kron)
open import Arithmetic.SquarePairedTarget semiring using (output; U; one)
open import Arithmetic.SquareDiagonalPairs R
  using (pairₐ; pairᵦ; zip-pairs; productShape; transport; transport-agrees)

------------------------------------------------------------------------
-- The maps removing the trivial unit factor q²·1 and 1·q², and their sections.

removeA : ∀ q → Fin ((q · q) · 1) → Fin (q · q)
removeA q = quotient 1

removeB : ∀ q → Fin (1 · (q · q)) → Fin (q · q)
removeB q = remainder {1} (q · q)

embedA : ∀ q → Fin (q · q) → Fin ((q · q) · 1)
embedA q x = combine {q · q} {1} x zero

embedB : ∀ q → Fin (q · q) → Fin (1 · (q · q))
embedB q x = combine {1} {q · q} zero x

removeA-embedA : ∀ q (x : Fin (q · q)) → removeA q (embedA q x) ≡ x
removeA-embedA q x = cong proj₁ (remQuot-combine {q · q} {1} x zero)

removeB-embedB : ∀ q (x : Fin (q · q)) → removeB q (embedB q x) ≡ x
removeB-embedB q x = cong proj₂ (remQuot-combine {1} {q · q} zero x)

------------------------------------------------------------------------
-- Every index of `output q` comes from a product index: `transport` restricted by `section` is the identity.

section : ∀ q → Index (output q) → Index (productShape q)
section q (xa , xa′ , xb , xb′ , rest) = embedA q xa , embedA q xa′ , embedB q xb , embedB q xb′ , rest

section-transport : ∀ q (i : Index (output q)) → transport q (section q i) ≡ i
section-transport q (xa , xa′ , xb , xb′ , rest) =
  cong₂ _,_ (removeA-embedA q xa)
    (cong₂ _,_ (removeA-embedA q xa′)
      (cong₂ _,_ (removeB-embedB q xb)
        (cong₂ _,_ (removeB-embedB q xb′) refl)))

------------------------------------------------------------------------
-- Every product index already maps to an index of `output q`, via `transport`; the entry equation at an
-- arbitrary index of `output q` then follows from `transport-agrees` and the section above.

restricts-agrees : ∀ q (i : Index (output q)) →
  U {q} i ≈ kron (zip-pairs q) (pairₐ q) (pairᵦ q) (section q i)
restricts-agrees q i =
  subst (λ j → U {q} j ≈ kron (zip-pairs q) (pairₐ q) (pairᵦ q) (section q i))
          (section-transport q i) (transport-agrees q (section q i))

------------------------------------------------------------------------
-- Nonvanishing: for positive q, a fully matched index gives a nonzero product entry.

matched-index : ∀ q (a α b β : Fin q) → Index (output q)
matched-index q a α b β = combine a α , combine a α , combine b β , combine b β , zero , tt

product-matched : ∀ q (a α b β : Fin q) → Index (productShape q)
product-matched q a α b β = section q (matched-index q a α b β)

kron-value : ∀ q (a α b β : Fin q) →
  kron (zip-pairs q) (pairₐ q) (pairᵦ q) (product-matched q a α b β) ≈ 1#
kron-value q a α b β = trans (sym (restricts-agrees q (matched-index q a α b β))) (one a α b β zero)

entry : ∀ q (a α b β : Fin q) → ¬ (kron (zip-pairs q) (pairₐ q) (pairᵦ q) (product-matched q a α b β) ≈ 0#)
entry q a α b β eq = one≉zero (trans (sym (kron-value q a α b β)) eq)
