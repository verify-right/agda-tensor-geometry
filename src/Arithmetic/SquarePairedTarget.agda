{-# OPTIONS --safe --without-K #-}
-- The output tensor of the five-site shape in Eto's Theorem 7.8, not the five-leg contraction.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- The legs are a, a′, b, b′, O. Each vertex leg has dimension q · q and O has dimension 1. The two output
-- EPR pairs join a to a′ and b to b′, so an entry is the product of the two identity matrices on Fin (q · q),
--   U(x_a, x_a′, x_b, x_b′, _) = δ(x_a, x_a′) · δ(x_b, x_b′)                         (`U`).
-- Each Fin (q · q) index decodes by `Data.Fin.Base.remQuot`, outer component first, and
-- `Arithmetic.SquareWireDelta.I-combine` splits each identity entry,
--   δ(x_a, x_a′) ≈ δ(a, c) · δ(a′, c′)                                                (`factor`),
-- giving four component deltas (`decoded`). The outer components are the primary labels. If either primary
-- mismatches, `SquareStar.I-off` makes that factor 0#, so the entry is 0# (`off`). A fully matched index has
-- both paired arguments equal. Each identity entry is then 1# by `SquareStar.I-diag`, and the product is 1#
-- (`one`). An element of Fin q exists only for positive q.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquarePairedTarget {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; 0#; 1#; reflexive; trans; *-cong; *-congˡ; *-congʳ
                       ; *-identityˡ; zeroˡ; zeroʳ)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≢_) renaming (cong₂ to ≡-cong₂; sym to ≡-sym)
open import Tensor.Index using (Shape; Index)
open import Matrix.Base R using (I)
open import Arithmetic.SquareStar R using (I-diag; I-off)
open import Arithmetic.SquareWireDelta R using (I-combine)

-- Vertex legs q · q, and a singleton at O.
output : ℕ → Shape
output q = (q · q) ∷ (q · q) ∷ (q · q) ∷ (q · q) ∷ 1 ∷ []

-- Outer and inner components. `combine` puts the outer index first.
primary : ∀ {q} → Fin (q · q) → Fin q
primary {q} i = proj₁ (remQuot {q} q i)

secondary : ∀ {q} → Fin (q · q) → Fin q
secondary {q} i = proj₂ (remQuot {q} q i)

U : ∀ {q} → Index (output q) → Carrier
U (xa , xa′ , xb , xb′ , _) = I xa xa′ * I xb xb′

------------------------------------------------------------------------
-- One identity entry, then the product of the two EPR pairs.

factor : ∀ {q} (i j : Fin (q · q)) →
  I i j ≈ I (primary {q} i) (primary {q} j) * I (secondary {q} i) (secondary {q} j)
factor {q} i j =
  trans (reflexive (≡-cong₂ I (≡-sym (combine-remQuot {q} q i)) (≡-sym (combine-remQuot {q} q j))))
        (I-combine (primary {q} i) (primary {q} j) (secondary {q} i) (secondary {q} j))

decoded : ∀ {q} (xa xa′ xb xb′ : Fin (q · q)) (o : Fin 1) →
  U {q} (xa , xa′ , xb , xb′ , o , tt) ≈
    (I (primary {q} xa) (primary {q} xa′) * I (secondary {q} xa) (secondary {q} xa′)) *
    (I (primary {q} xb) (primary {q} xb′) * I (secondary {q} xb) (secondary {q} xb′))
decoded {q} xa xa′ xb xb′ o = *-cong (factor {q} xa xa′) (factor {q} xb xb′)

------------------------------------------------------------------------
-- A mismatch of either outer label kills the entry.

off : ∀ {q} {xa xa′ xb xb′ : Fin (q · q)} (o : Fin 1) →
  primary {q} xa ≢ primary {q} xa′ ⊎ primary {q} xb ≢ primary {q} xb′ →
  U {q} (xa , xa′ , xb , xb′ , o , tt) ≈ 0#
off {q} {xa} {xa′} {xb} {xb′} o (inj₁ ne) =
  trans (decoded {q} xa xa′ xb xb′ o)
        (trans (*-congʳ (trans (*-congʳ (I-off ne)) (zeroˡ _))) (zeroˡ _))
off {q} {xa} {xa′} {xb} {xb′} o (inj₂ ne) =
  trans (decoded {q} xa xa′ xb xb′ o)
        (trans (*-congˡ (trans (*-congʳ (I-off ne)) (zeroˡ _))) (zeroʳ _))

------------------------------------------------------------------------
-- Both paired indices equal, so each identity entry is 1# and the product is 1#.

one : ∀ {q} (a α b β : Fin q) (o : Fin 1) →
  U {q} (combine a α , combine a α , combine b β , combine b β , o , tt) ≈ 1#
one a α b β o =
  trans (*-cong (I-diag (combine a α)) (I-diag (combine b β))) (*-identityˡ _)
