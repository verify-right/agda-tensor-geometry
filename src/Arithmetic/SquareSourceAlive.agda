{-# OPTIONS --safe --without-K #-}
-- Nonvanishing of the wire-label source of Eto's Theorem 7.8.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", p. 33,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Arithmetic.SquareSupplyRestriction.At.source is T_C ⊗ four wires, read before the
-- centre selector of the restriction is applied. At four independent node labels
-- ℓ₁, ℓ′, m, m′ packed by Arithmetic.SquareCentrePacking.pack into the centre index,
-- and at vertex indices combine h ℓ₁, combine h ℓ′, combine k m, combine k m′ (the
-- same primary label on each opposite pair), SquareWireSupply.source-entry's four
-- identity factors are all diagonal, so the entry is the centre coefficient
-- T_C(h,h,k,k) = C(h,k) (Arithmetic.SquareStar.centre, by the same diagonal pattern
-- as star-diagonal). If C h k is apart from zero, that one entry of the source is
-- apart from zero.
--
-- Arithmetic.SquareSupplyAlive already proves the restricted tensor S is nonzero
-- from its own matched entry; this module proves the unrestricted source is
-- nonzero, independently, one step earlier in the restriction.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSourceAlive {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _≉_; refl; reflexive; 1#; _*_; trans; sym; *-cong; *-identityˡ; *-identityʳ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as PE
open PE using (_≡_; cong; cong₂) renaming (refl to ≡-refl)
open import Matrix.Base semiring using (Matrix; I)
open import Tensor.Finite R using (Index)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.SquareWireSupply semiring using (source-entry)
import Arithmetic.SquareSupplyRestriction R as Restriction
import Arithmetic.SquareSupplyTensor R as SupplyTensor
import Arithmetic.SquareCentrePacking as Packing

-- Two diagonal identity entries multiply to 1#.
diag2 : ∀ {n} (i j : Fin n) → I i i * I j j ≈ 1#
diag2 i j = trans (*-cong (I-diag i) (I-diag j)) (*-identityˡ _)

module At (q L : ℕ) where
  open Restriction.At q L using (source; vertex; wires; o-part; o′-part; p-part; p′-part)
  open SupplyTensor.At q L using (primary; node; primary-combine; node-combine)
  open Packing L using (pack; o-pack; o′-pack; p-pack; p′-pack)

  -- The source index with independent node labels ℓ₁, ℓ′, m, m′ on the four
  -- vertices, shared primary labels h, k on each opposite pair, and the centre
  -- packing the same four node labels in the wire order (o, o′, p, p′).
  index : (h k : Fin q) (ℓ₁ ℓ′ m m′ : Fin L) →
    Index (vertex ∷ vertex ∷ vertex ∷ vertex ∷ wires ∷ [])
  index h k ℓ₁ ℓ′ m m′ =
    combine h ℓ₁ , combine h ℓ′ , combine k m , combine k m′ , pack ℓ₁ ℓ′ m m′ , tt

  private
    -- The four wire deltas, at matching centre coordinates, collapse to 1#.
    node-one : (ℓ₁ ℓ′ m m′ : Fin L) →
      (I ℓ₁ ℓ₁ * I ℓ′ ℓ′) * (I m m * I m′ m′) ≈ 1#
    node-one ℓ₁ ℓ′ m m′ = trans (*-cong (diag2 ℓ₁ ℓ′) (diag2 m m′)) (*-identityˡ _)

    -- The centre coefficient at matching primary labels is C h k.
    centre-one : (h k : Fin q) (C : Matrix q q) → I h h * (I k k * C h k) ≈ C h k
    centre-one h k C =
      trans (*-cong (I-diag h) (trans (*-cong (I-diag k) refl) (*-identityˡ _)))
            (*-identityˡ _)

    -- Reading source-entry's twelve arguments off a flat tuple.
    read : (C : Matrix q q) →
      Fin q × Fin q × Fin q × Fin q × Fin L × Fin L × Fin L × Fin L × Fin L × Fin L × Fin L × Fin L →
      Carrier
    read C (h0 , h1 , k0 , k1 , ℓa , ℓb , ma , mb , oa , ob , pa , pb) =
      source-entry C h0 h1 k0 k1 ℓa ℓb ma mb oa ob pa pb

    -- Decoding `index` recovers source-entry's arguments at
    -- (h, h, k, k, ℓ₁, ℓ′, m, m′, ℓ₁, ℓ′, m, m′).
    decode : (h k : Fin q) (ℓ₁ ℓ′ m m′ : Fin L) (C : Matrix q q) →
      source C (index h k ℓ₁ ℓ′ m m′) ≡
      source-entry C h h k k ℓ₁ ℓ′ m m′ ℓ₁ ℓ′ m m′
    decode h k ℓ₁ ℓ′ m m′ C = cong (read C) packed
      where
      packed :
        ( primary (combine h ℓ₁)
        , primary (combine h ℓ′)
        , primary (combine k m)
        , primary (combine k m′)
        , node (combine h ℓ₁)
        , node (combine h ℓ′)
        , node (combine k m)
        , node (combine k m′)
        , o-part (pack ℓ₁ ℓ′ m m′)
        , o′-part (pack ℓ₁ ℓ′ m m′)
        , p-part (pack ℓ₁ ℓ′ m m′)
        , p′-part (pack ℓ₁ ℓ′ m m′)
        ) ≡ (h , h , k , k , ℓ₁ , ℓ′ , m , m′ , ℓ₁ , ℓ′ , m , m′)
      e1 = primary-combine h ℓ₁
      e2 = primary-combine h ℓ′
      e3 = primary-combine k m
      e4 = primary-combine k m′
      e5 = node-combine h ℓ₁
      e6 = node-combine h ℓ′
      e7 = node-combine k m
      e8 = node-combine k m′
      e9 = o-pack ℓ₁ ℓ′ m m′
      e10 = o′-pack ℓ₁ ℓ′ m m′
      e11 = p-pack ℓ₁ ℓ′ m m′
      e12 = p′-pack ℓ₁ ℓ′ m m′

      packed = cong₂ _,_ e1 (cong₂ _,_ e2 (cong₂ _,_ e3 (cong₂ _,_ e4
                 (cong₂ _,_ e5 (cong₂ _,_ e6 (cong₂ _,_ e7 (cong₂ _,_ e8
                   (cong₂ _,_ e9 (cong₂ _,_ e10 (cong₂ _,_ e11 e12))))))))))

  entry : (C : Matrix q q) (h k : Fin q) (ℓ₁ ℓ′ m m′ : Fin L) →
    source C (index h k ℓ₁ ℓ′ m m′) ≈ C h k
  entry C h k ℓ₁ ℓ′ m m′ =
    trans (reflexive (decode h k ℓ₁ ℓ′ m m′ C))
      (trans (*-cong (centre-one h k C) (node-one ℓ₁ ℓ′ m m′)) (*-identityʳ _))
