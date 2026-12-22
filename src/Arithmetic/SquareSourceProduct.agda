{-# OPTIONS --safe --without-K #-}
-- The wire-label source of Eto's Theorem 7.8 as a coefficient times a four-leg star.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", p. 33,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `Arithmetic.SquareSupplyRestriction.At.source` is the tensor read before the
-- centre selector of the restriction.  Its entry,
-- `Arithmetic.SquareWireSupply.source-entry`, is a product of two independent
-- parts:
--
--   * the four-index coefficient T_C(h, h′, k, k′), which depends only on the
--     primary labels of the four vertex indices.  T_C is
--     `Arithmetic.SquareStar.centre`;
--   * the four wire deltas joining the node labels to the four centre labels,
--     which depend only on the node labels and the centre index.
--
-- `Arithmetic.SquareRadialStar.At` identifies the second part with
-- `Arithmetic.StarRestriction.star` on the four L-legs
-- `At.legs = L ∷ L ∷ L ∷ L ∷ []`: `At.wireDeltas` reads the centre last,
-- `star legs` reads it first, and `At.centre` is the bijection
-- Fin wires ≅ Fin (size legs) between the two centre layouts, with inverse
-- `At.uncentre`.  This module combines the two facts; neither is reproved.
--
-- Two directions, both at the leg order a, a′, b, b′, O.
--
--   `factors`     at an arbitrary source index (a, a′, b, b′, w) the source
--                 entry equals T_C at the four primary labels times the star
--                 entry at centre index `centre w` and the four node labels in
--                 the order (ℓ, ℓ′, m, m′).  The centre moves from the last
--                 position to the first; the L-legs keep their order.  The two
--                 sides of the semiring product are already the same term, so
--                 only the wire factor needs the radial-star entry equality.
--
--   `index`       the index map back: from four primary labels h, h′, k, k′ and
--                 a star index (j, ℓ, ℓ′, m, m′) it builds the source index with
--                 vertex labels `combine h ℓ`, …, and centre `uncentre j`;
--   `assembles`   the entries agree at that index, by `factors` together with
--                 `primary-combine`, `node-combine` and `centre-uncentre`.
--
-- `Arithmetic.SquareSourceAlive.At.entry` is the special case in which all four
-- wires are diagonal and T_C collapses to C(h, k); it is proved there and is not
-- reproved here.
--
-- This module proves no price inequality and does not permute the legs.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSourceProduct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _*_; reflexive; trans; *-congˡ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as PE
open PE using (_≡_; cong; cong₂)
open import Matrix.Base semiring using (Matrix)
open import Tensor.Index using (Index)
open import Arithmetic.StarRestriction R using (size; star)
open import Arithmetic.SquareStar semiring using () renaming (centre to T)
import Arithmetic.SquareSupplyRestriction R as Restriction
import Arithmetic.SquareSupplyTensor R as SupplyTensor
import Arithmetic.SquareRadialStar R as RadialStar

module At (q L : ℕ) where

  open Restriction.At q L using (source; vertex; wires)
  open SupplyTensor.At q L using (primary; node; primary-combine; node-combine)
  open RadialStar.At L using (legs; centre; uncentre; centre-uncentre)
    renaming (entry to star-entry)

  ------------------------------------------------------------------------
  -- Direction 1.  The source entry factors into T_C and the star entry.

  factors : (C : Matrix q q) (a a′ b b′ : Fin vertex) (w : Fin wires) →
    source C (a , a′ , b , b′ , w , tt)
      ≈ T C (primary a) (primary a′) (primary b) (primary b′)
          * star legs (centre w , node a , node a′ , node b , node b′ , tt)
  factors C a a′ b b′ w = *-congˡ (star-entry (node a) (node a′) (node b) (node b′) w)

  ------------------------------------------------------------------------
  -- Direction 2.  The index map back from a star index to a source index.

  index : (h h′ k k′ : Fin q) → Index (size legs ∷ legs) →
    Index (vertex ∷ vertex ∷ vertex ∷ vertex ∷ wires ∷ [])
  index h h′ k k′ (j , ℓ₁ , ℓ′ , m , m′ , tt) =
    combine h ℓ₁ , combine h′ ℓ′ , combine k m , combine k′ m′ , uncentre j , tt

  private

    -- The right-hand side of `factors`, read off a flat tuple of the four
    -- primary labels, the star centre and the four node labels.
    read : (C : Matrix q q) →
      Fin q × Fin q × Fin q × Fin q × Fin (size legs) × Fin L × Fin L × Fin L × Fin L →
      Carrier
    read C (h0 , h1 , k0 , k1 , j , ℓ₁ , ℓ′ , m , m′) =
      T C h0 h1 k0 k1 * star legs (j , ℓ₁ , ℓ′ , m , m′ , tt)

  -- At the index map back, both entries are T_C h h′ k k′ times the star entry.
  assembles : (C : Matrix q q) (h h′ k k′ : Fin q) (i : Index (size legs ∷ legs)) →
    source C (index h h′ k k′ i) ≈ T C h h′ k k′ * star legs i
  assembles C h h′ k k′ (j , ℓ₁ , ℓ′ , m , m′ , tt) =
    trans (factors C (combine h ℓ₁) (combine h′ ℓ′) (combine k m) (combine k′ m′) (uncentre j))
          (reflexive (cong (read C) labels))
    where
    labels :
      ( primary (combine h ℓ₁)
      , primary (combine h′ ℓ′)
      , primary (combine k m)
      , primary (combine k′ m′)
      , centre (uncentre j)
      , node (combine h ℓ₁)
      , node (combine h′ ℓ′)
      , node (combine k m)
      , node (combine k′ m′)
      ) ≡ (h , h′ , k , k′ , j , ℓ₁ , ℓ′ , m , m′)
    labels =
      cong₂ _,_ (primary-combine h ℓ₁)
     (cong₂ _,_ (primary-combine h′ ℓ′)
     (cong₂ _,_ (primary-combine k m)
     (cong₂ _,_ (primary-combine k′ m′)
     (cong₂ _,_ (centre-uncentre j)
     (cong₂ _,_ (node-combine h ℓ₁)
     (cong₂ _,_ (node-combine h′ ℓ′)
     (cong₂ _,_ (node-combine k m) (node-combine k′ m′))))))))
