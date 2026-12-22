{-# OPTIONS --safe --without-K #-}
-- Moving the centre of the four-leg radial star from the first leg to the last.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", p. 33,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `Arithmetic.StarRestriction.star` puts the centre of a star **first**:
-- its shape is `size legs ∷ L ∷ L ∷ L ∷ L ∷ []`.  The source tensor of
-- `Arithmetic.SquareSupplyRestriction.At` puts the centre **last**, after the
-- four vertex legs: `L ∷ L ∷ L ∷ L ∷ wires ∷ []`, with the vertex legs in the
-- order (ℓ, ℓ′, m, m′) of the sites a, a′, b, b′ and the centre at O.
-- `Arithmetic.SquareRadialStar.At.entry` compares the two tensors entrywise
-- after the centre bijection `At.centre : Fin wires → Fin (size legs)`.
--
-- This module records that change of leg order as a single
-- `Arithmetic.SquarePriceTransport.Relabelling` of the centre-first shape as
-- the centre-last shape, and reads the entry equality off it.  The permutation
-- of leg positions is the 5-cycle
--
--     position in the star index   0 (centre)  1 (ℓ)  2 (ℓ′)  3 (m)  4 (m′)
--     position in the source order      4        0      1       2      3
--
-- so `pos`, which sends a source position to the star position it reads, is
--
--     pos 0 = 1,  pos 1 = 2,  pos 2 = 3,  pos 3 = 4,  pos 4 = 0 .
--
-- `inv` is its inverse and `pos-inv`, `inv-pos` are the two round trips, from
-- which `pos-inj` and `pos-onto` follow.  `write` is the induced index map
-- `(ℓ, ℓ′, m, m′, j) ↦ (j, ℓ, ℓ′, m, m′)`, and `coherent` checks that it is
-- the map induced by `pos`, coordinate by coordinate.
--
-- `starLast` is the relabelled star.  `entry-centre` and `entry-uncentre` are
-- the entry equality against the source wire deltas, in the two directions of
-- the centre bijection; both are `Arithmetic.SquareRadialStar.At.entry` read
-- through `write`, and reuse `At.centre`, `At.uncentre` and
-- `At.centre-uncentre`.  The centre bijection is not reproved here.
--
-- Sites.  `sitesFirst` places the legs of the centre-first shape at
-- (O, a, a′, b, b′) and `sitesLast` places the legs of the centre-last shape at
-- (a, a′, b, b′, O).  `sites-travel` proves `sitesLast ≗ sitesFirst ∘ pos`:
-- the sites travel with the legs, which is the shape in which a placed price
-- compares the two tensors.  The centre leg has dimension `size legs`, not 1,
-- so no price statement follows from this permutation alone;
-- `Arithmetic.SquarePriceTransport.Placed.Relabel.relabel-price` is a field of
-- an interface, an assumption a client must supply, not a theorem proved here.
-- This module proves no price inequality.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareStarOrder {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (_≈_; sym; trans; reflexive)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; []; lookup)
open import Data.Fin.Base using (Fin; zero; suc; cast)
open import Data.Fin.Properties using (cast-is-id)
open import Data.Product.Base using (_,_; ∃)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.StarRestriction R using (size; star)
open import Arithmetic.SquarePriceTransport R using (Relabelling; move; lookupIndex)
import Arithmetic.SquareRadialStar R as Radial
import Arithmetic.SquareCentrePacking as Packing

------------------------------------------------------------------------
-- The five sites of the weighted square: four vertices and the centre.

data Site : Set where
  a a′ b b′ O : Site

module At (L : ℕ) where

  open Packing L using (wires)
  open Radial.At L using (legs; wireDeltas; centre; uncentre; centre-uncentre; entry)

  -- Centre first, as produced by `Arithmetic.StarRestriction.star`.
  centreFirst : Shape
  centreFirst = size legs ∷ L ∷ L ∷ L ∷ L ∷ []

  -- Centre last, as consumed by the source tensor.
  centreLast : Shape
  centreLast = L ∷ L ∷ L ∷ L ∷ size legs ∷ []

  ------------------------------------------------------------------------
  -- The leg permutation

  -- `pos k` is the position in `centreFirst` of leg `k` of `centreLast`.
  pos : Fin 5 → Fin 5
  pos zero                             = suc zero
  pos (suc zero)                       = suc (suc zero)
  pos (suc (suc zero))                 = suc (suc (suc zero))
  pos (suc (suc (suc zero)))           = suc (suc (suc (suc zero)))
  pos (suc (suc (suc (suc zero))))     = zero
  pos (suc (suc (suc (suc (suc ())))))

  -- `inv k` is the position in `centreLast` of leg `k` of `centreFirst`.
  inv : Fin 5 → Fin 5
  inv zero                             = suc (suc (suc (suc zero)))
  inv (suc zero)                       = zero
  inv (suc (suc zero))                 = suc zero
  inv (suc (suc (suc zero)))           = suc (suc zero)
  inv (suc (suc (suc (suc zero))))     = suc (suc (suc zero))
  inv (suc (suc (suc (suc (suc ())))))

  pos-inv : ∀ k → pos (inv k) E.≡ k
  pos-inv zero                             = E.refl
  pos-inv (suc zero)                       = E.refl
  pos-inv (suc (suc zero))                 = E.refl
  pos-inv (suc (suc (suc zero)))           = E.refl
  pos-inv (suc (suc (suc (suc zero))))     = E.refl
  pos-inv (suc (suc (suc (suc (suc ())))))

  inv-pos : ∀ k → inv (pos k) E.≡ k
  inv-pos zero                             = E.refl
  inv-pos (suc zero)                       = E.refl
  inv-pos (suc (suc zero))                 = E.refl
  inv-pos (suc (suc (suc zero)))           = E.refl
  inv-pos (suc (suc (suc (suc zero))))     = E.refl
  inv-pos (suc (suc (suc (suc (suc ())))))

  pos-inj : ∀ {k l} → pos k E.≡ pos l → k E.≡ l
  pos-inj {k} {l} eq =
    E.trans (E.sym (inv-pos k)) (E.trans (E.cong inv eq) (inv-pos l))

  pos-onto : ∀ k → ∃ λ l → pos l E.≡ k
  pos-onto k = inv k , pos-inv k

  -- The permuted legs have the same dimensions.
  dims : ∀ k → lookup centreFirst (pos k) E.≡ lookup centreLast k
  dims zero                             = E.refl
  dims (suc zero)                       = E.refl
  dims (suc (suc zero))                 = E.refl
  dims (suc (suc (suc zero)))           = E.refl
  dims (suc (suc (suc (suc zero))))     = E.refl
  dims (suc (suc (suc (suc (suc ())))))

  -- The induced index map: the centre coordinate moves to the front.
  write : Index centreLast → Index centreFirst
  write (ℓ₁ , ℓ′ , m , m′ , j , tt) = j , ℓ₁ , ℓ′ , m , m′ , tt

  coherent : ∀ j k →
    cast (dims k) (lookupIndex (write j) (pos k)) E.≡ lookupIndex j k
  coherent (ℓ₁ , ℓ′ , m , m′ , j , tt) zero                         = cast-is-id E.refl ℓ₁
  coherent (ℓ₁ , ℓ′ , m , m′ , j , tt) (suc zero)                   = cast-is-id E.refl ℓ′
  coherent (ℓ₁ , ℓ′ , m , m′ , j , tt) (suc (suc zero))             = cast-is-id E.refl m
  coherent (ℓ₁ , ℓ′ , m , m′ , j , tt) (suc (suc (suc zero)))       = cast-is-id E.refl m′
  coherent (ℓ₁ , ℓ′ , m , m′ , j , tt) (suc (suc (suc (suc zero)))) = cast-is-id E.refl j
  coherent _ (suc (suc (suc (suc (suc ())))))

  reorder : Relabelling centreFirst centreLast
  reorder = record
    { pos = pos ; pos-inj = pos-inj ; pos-onto = pos-onto
    ; dims = dims ; write = write ; coherent = coherent }

  ------------------------------------------------------------------------
  -- The reordered star and its entries

  starLast : Tensor centreLast
  starLast = move reorder (star legs)

  -- The source wire deltas against the reordered star, at a source centre index.
  entry-centre : ∀ (ℓ₁ ℓ′ m m′ : Fin L) (w : Fin wires) →
    wireDeltas (ℓ₁ , ℓ′ , m , m′ , w , tt)
      ≈ starLast (ℓ₁ , ℓ′ , m , m′ , centre w , tt)
  entry-centre = entry

  -- The same equality read at an arbitrary star centre index.
  entry-uncentre : ∀ (ℓ₁ ℓ′ m m′ : Fin L) (j : Fin (size legs)) →
    starLast (ℓ₁ , ℓ′ , m , m′ , j , tt)
      ≈ wireDeltas (ℓ₁ , ℓ′ , m , m′ , uncentre j , tt)
  entry-uncentre ℓ₁ ℓ′ m m′ j = trans
    (reflexive (E.cong (λ k → starLast (ℓ₁ , ℓ′ , m , m′ , k , tt))
                       (E.sym (centre-uncentre j))))
    (sym (entry ℓ₁ ℓ′ m m′ (uncentre j)))

  ------------------------------------------------------------------------
  -- Placing the legs: the centre leg sits at O in both orders.

  sitesFirst : Fin 5 → Site
  sitesFirst zero                             = O
  sitesFirst (suc zero)                       = a
  sitesFirst (suc (suc zero))                 = a′
  sitesFirst (suc (suc (suc zero)))           = b
  sitesFirst (suc (suc (suc (suc zero))))     = b′
  sitesFirst (suc (suc (suc (suc (suc ())))))

  sitesLast : Fin 5 → Site
  sitesLast zero                             = a
  sitesLast (suc zero)                       = a′
  sitesLast (suc (suc zero))                 = b
  sitesLast (suc (suc (suc zero)))           = b′
  sitesLast (suc (suc (suc (suc zero))))     = O
  sitesLast (suc (suc (suc (suc (suc ())))))

  -- The sites travel with the legs.
  sites-travel : ∀ k → sitesLast k E.≡ sitesFirst (pos k)
  sites-travel zero                             = E.refl
  sites-travel (suc zero)                       = E.refl
  sites-travel (suc (suc zero))                 = E.refl
  sites-travel (suc (suc (suc zero)))           = E.refl
  sites-travel (suc (suc (suc (suc zero))))     = E.refl
  sites-travel (suc (suc (suc (suc (suc ())))))
