{-# OPTIONS --safe --without-K #-}
-- The four source wires of Eto's Theorem 7.8 as a radial star on four L-legs.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", p. 33,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- The source tensor of `Arithmetic.SquareSupplyRestriction.At` carries, besides
-- T_C, the product of four wire deltas
--
--     (I ℓ o * I ℓ′ o′) * (I m p * I m′ p′)                       (`wireDeltas`)
--
-- joining the four vertex labels (ℓ, ℓ′, m, m′) to the four centre labels
-- (o, o′, p, p′).  Its centre index is one element of `Fin wires` with
-- wires = L · L · L · L, left-associated, packed by
-- `Arithmetic.SquareCentrePacking.pack` and read **last**.
--
-- `Arithmetic.StarRestriction.star` is the same object in a different layout:
-- `star ds (j , i) = I (encode ds i) j`, so its centre is a single index of
-- `Fin (size ds)`, read **first**, and `size (L ∷ L ∷ L ∷ L ∷ [])` is the
-- right-associated product L · (L · (L · (L · 1))).
--
-- Two index changes separate the two descriptions.
--
--   Centre.  `centre`/`uncentre` is a bijection Fin wires ≅ Fin (size legs),
--   namely `encode legs` after the four projections of the source packing, with
--   inverse `pack` after `decode legs`.  Both round trips are proved
--   (`centre-uncentre`, `uncentre-centre`), by `pack-parts` and `parts-pack` of
--   `Arithmetic.SquareCentrePacking` together with the two directions of the
--   star encoding (`Arithmetic.StarRestriction.recover` and `reassemble`
--   below).  `centre-pack` states the bijection on a packed four-tuple.
--
--   Leg order.  The centre moves from the last position of `wireDeltas` to the
--   first position of `star`, the four L-legs keeping their order; `entry`
--   is the resulting entry equality, written out at explicit indices.
--
-- `reassemble` is the converse of `recover`: `encode ds` and `decode ds` are
-- mutually inverse, by `Data.Fin.Properties.combine-remQuot`.  It is proved
-- here rather than in `Arithmetic.StarRestriction`, which needs only one
-- direction.
--
-- This module does not factor the source tensor into the square of C and this
-- star, and proves no price inequality.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareRadialStar {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _*_; trans; sym; *-congˡ; *-assoc; *-identityʳ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; combine; remQuot; zero)
open import Data.Fin.Properties using (combine-remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor; I)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.StarRestriction R using (size; encode; decode; recover; star)
open import Arithmetic.SquareWireDelta semiring using (I-combine)
open import Arithmetic.SquareStar semiring using (I-diag)
import Arithmetic.SquareCentrePacking as Packing

------------------------------------------------------------------------
-- `encode ds` and `decode ds` are mutually inverse.

reassemble : ∀ ds j → encode ds (decode ds j) E.≡ j
reassemble []       zero = E.refl
reassemble (d ∷ ds) j    = E.trans
  (E.cong (combine (proj₁ p)) (reassemble ds (proj₂ p)))
  (combine-remQuot {d} (size ds) j)
  where p = remQuot {d} (size ds) j

module At (L : ℕ) where

  open Packing L using (wires; pack; o-part; o′-part; p-part; p′-part; parts-pack; pack-parts)

  -- The four wires toward a, a′, b, b′, in the vertex order of the source.
  legs : Shape
  legs = L ∷ L ∷ L ∷ L ∷ []

  -- Centre of the source: one packed index, read last.
  wireDeltas : Tensor (L ∷ L ∷ L ∷ L ∷ wires ∷ [])
  wireDeltas (ℓ₁ , ℓ′ , m , m′ , w , tt) =
    (I ℓ₁ (o-part w) * I ℓ′ (o′-part w)) * (I m (p-part w) * I m′ (p′-part w))

  ------------------------------------------------------------------------
  -- The centre bijection Fin wires ≅ Fin (size legs).

  parts : Fin wires → Index legs
  parts w = o-part w , o′-part w , p-part w , p′-part w , tt

  packIndex : Index legs → Fin wires
  packIndex (o , o′ , p , p′ , tt) = pack o o′ p p′

  parts-packIndex : ∀ i → parts (packIndex i) E.≡ i
  parts-packIndex (o , o′ , p , p′ , tt) =
    E.cong (λ t → proj₁ t , proj₁ (proj₂ t) , proj₁ (proj₂ (proj₂ t)) , proj₂ (proj₂ (proj₂ t)) , tt)
           (parts-pack o o′ p p′)

  centre : Fin wires → Fin (size legs)
  centre w = encode legs (parts w)

  uncentre : Fin (size legs) → Fin wires
  uncentre j = packIndex (decode legs j)

  uncentre-centre : ∀ w → uncentre (centre w) E.≡ w
  uncentre-centre w = E.trans (E.cong packIndex (recover legs (parts w))) (pack-parts w)

  centre-uncentre : ∀ j → centre (uncentre j) E.≡ j
  centre-uncentre j = E.trans
    (E.cong (encode legs) (parts-packIndex (decode legs j)))
    (reassemble legs j)

  -- On a packed four-tuple the bijection is the star encoding of that tuple.
  centre-pack : ∀ o o′ p p′ → centre (pack o o′ p p′) E.≡ encode legs (o , o′ , p , p′ , tt)
  centre-pack o o′ p p′ = E.cong (encode legs) (parts-packIndex (o , o′ , p , p′ , tt))

  ------------------------------------------------------------------------
  -- One delta on the right-associated star encoding splits into four deltas.
  -- `end` is the sole index of the empty tail, encode [] tt.

  end : Fin (size [])
  end = zero

  encode-delta : ∀ (ℓ₁ ℓ′ m m′ o o′ p p′ : Fin L) →
    I (encode legs (ℓ₁ , ℓ′ , m , m′ , tt)) (encode legs (o , o′ , p , p′ , tt))
      ≈ I ℓ₁ o * (I ℓ′ o′ * (I m p * I m′ p′))
  encode-delta ℓ₁ ℓ′ m m′ o o′ p p′ = trans
    (I-combine ℓ₁ o (combine ℓ′ (combine m (combine m′ end)))
                    (combine o′ (combine p (combine p′ end))))
    (*-congˡ (trans
      (I-combine ℓ′ o′ (combine m (combine m′ end)) (combine p (combine p′ end)))
      (*-congˡ (trans
        (I-combine m p (combine m′ end) (combine p′ end))
        (*-congˡ (trans (I-combine m′ p′ end end)
          (trans (*-congˡ (I-diag end)) (*-identityʳ (I m′ p′)))))))))

  ------------------------------------------------------------------------
  -- The entry equality: centre last becomes centre first, legs unchanged.

  entry : ∀ (ℓ₁ ℓ′ m m′ : Fin L) (w : Fin wires) →
    wireDeltas (ℓ₁ , ℓ′ , m , m′ , w , tt) ≈ star legs (centre w , ℓ₁ , ℓ′ , m , m′ , tt)
  entry ℓ₁ ℓ′ m m′ w = trans
    (*-assoc (I ℓ₁ (o-part w)) (I ℓ′ (o′-part w)) (I m (p-part w) * I m′ (p′-part w)))
    (sym (encode-delta ℓ₁ ℓ′ m m′ (o-part w) (o′-part w) (p-part w) (p′-part w)))
