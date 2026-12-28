{-# OPTIONS --safe --without-K #-}
-- Conditional half-perimeter bound of Eto, Lemma A.5 (Triangle bound), for the concrete
-- preflat tensor world over ℚ with three legs (k = 2), `Arithmetic.PreflatWorld.world`.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Result: for every preflat price F on that world and every place y,
--     δ ∙ δ ≤ L 1,   δ = F y ⟨2⟩,   L w = F y (emb (triangle (w+1))),
-- and hence δ ∙ δ ≤ ab ∙ (bc ∙ ca) whenever L 1 ≤ ab ∙ (bc ∙ ca).
--
-- Hypothesis                           Status
-- P : Over.Preflat on `world`          explicit hypothesis; no preflat instance is constructed or claimed
-- Arch : LO.Archimedean                explicit hypothesis (a fact about the price carrier)
-- dec (IsZero decidable)               proved (`PreflatWorld.all0?`)
-- emb-restr, emb-kron, emb-nz          proved (`PreflatEmbedding.Triangle`)
-- label-⟨⟩ : ⟨m⟩ ≲ emb (label m)       proved here (relabel the copy legs by the identity)
-- Grouping L                           proved (`PreflatGrouping.Triangle.grouping`) from the above and P
-- packing                              proved (`TrianglePacking.Witness.packing`); not Behrend's theorem
-- Not claimed: existence of P, any spectral statement, any rank-product identification.
module Arithmetic.PreflatTriangleBound where

open import Algebra.Bundles using (CommutativeMonoid)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl)
open import Arithmetic.PreflatRational
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 2 using (world; Obj; obj; all0?; shape₀)
import Arithmetic.PreflatEmbedding ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 2 as E2
open E2.Triangle refl using (embᵗ; embᵗ-restr; embᵗ-kron; embᵗ-nz)
open import Arithmetic.Preflat
open import Arithmetic.TriangleSelection ℚ-semiring using (label; three)
open import Tensor.Reindex ℚ-semiring using (restricts-along)
import Arithmetic.PreflatGrouping as G
import Arithmetic.PreflatTriangleWiring as Wire
open TensorWorld world using (_≲_; ⟨_⟩; IsZero)

-- The zero test of a tensor in the world is decidable.
dec : ∀ t → IsZero t ⊎ ¬ IsZero t
dec (obj ds _ X) with all0? ds X
... | yes h = inj₁ h
... | no h  = inj₂ h

-- ⟨m⟩ ≲ emb (label m): the copy legs of `label m` are the identity relabelling of those of ⟨m⟩.
label-⟨⟩ : ∀ m → ⟨ m ⟩ ≲ embᵗ (label m)
label-⟨⟩ m = restricts-along (E2.idFn {m} shape₀ (three 1) refl) (E2.unit-relabel {m} shape₀ (three 1) refl)

module Bound
  (M : CommutativeMonoid _ _) (let open CommutativeMonoid M)
  (_≤v_ : Carrier → Carrier → Set)
  (isPO : IsPartialOrder _≈_ _≤v_)
  (∙-mono : ∀ {x y u v} → x ≤v y → u ≤v v → (x ∙ u) ≤v (y ∙ v))
  (cancelˡ : ∀ {x y z} → x ∙ y ≈ x ∙ z → y ≈ z)
  (Place Hom Pt : Set)
  (_∘ʰ_ : Place → Hom → Place) (push∗ : Hom → Obj → Obj)
  (wirePlace : Pt → Pt → Place) (wireT : Pt → Pt → Obj)
  (len : Pt → Pt → Carrier)
  (P : Over.Preflat M _≤v_ isPO ∙-mono cancelˡ world Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len)
  (y : Place)
  where

  private
    import Arithmetic.LinearOverhead M _≤v_ (IsPartialOrder.reflexive isPO) (IsPartialOrder.trans isPO) ∙-mono as LO
    module Tri = G.Triangle M _≤v_ isPO ∙-mono cancelˡ world Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len P y
      ℚ-semiring embᵗ embᵗ-restr embᵗ-kron embᵗ-nz
    module Wi = Wire M _≤v_ isPO ∙-mono cancelˡ world Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len P y
      ℚ-semiring

  module WithArch (Arch : LO.Archimedean) where
    open Wi.Triangle dec embᵗ embᵗ-restr label-⟨⟩ Arch Tri.grouping public
      using (L; δ; triangle-bound)

    -- Half-perimeter form: three wires whose total price bounds L 1 bound δ ∙ δ.
    perimeter : ∀ ab bc ca → L 1 ≤v (ab ∙ (bc ∙ ca)) → (δ ∙ δ) ≤v (ab ∙ (bc ∙ ca))
    perimeter ab bc ca = IsPartialOrder.trans isPO triangle-bound
