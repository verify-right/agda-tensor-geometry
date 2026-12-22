{-# OPTIONS --safe --without-K #-}
-- Copied powers of the four-wire source restrict to the paired target.
--
-- SquareSupplyRestriction.At.supply-restricts sends the wire-label tensor
-- source C to SquareSupplyTensor.At.S. Both tensors have legs a, a′, b, b′, O.
-- The centre leg is last. Its index on the source is (o, o′, p, p′).
-- Arithmetic.RestrictionPower.restricts-power lifts that witness through
-- Tensor.Legwise power. SquareActionLead.At.restricted then uses
-- m = (1 + k · 6n²)⁴ copies of the powered supply tensor. The same copies of
-- the powered source restrict to those copies of the powered supply, and
-- Tensor.Restriction.restricts-trans composes the two witnesses.
--
-- The copy step is restricts-copies. ⟨m⟩ ⊗ (−) is the legwise Kronecker
-- product with the diagonal unit. On each leg the matrix is the identity in
-- the copy index and the original matrix in the letter. CopyRestriction.copies
-- puts the copy index first and the legs are read from left to right, so the
-- order stays a, a′, b, b′, O. The supply matrices are the ones already stored
-- in supply-restricts and At.restricted.
--
-- The coefficient semiring of every Restricts record is the ring's
-- commutativeSemiring. T. Eto, The Integers We Thought We Knew, v1,
-- Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
module Arithmetic.SquareSupplyPower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (commutativeSemiring)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length; map) renaming (_∷_ to _∷ₗ_)
open import Data.Nat.Base using (ℕ; _^_; suc; _<_) renaming (_*_ to _×ₙ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Tensor.Restriction commutativeSemiring using (Restricts)
open import Tensor.Legwise using (module Ops; unpair)
open Ops commutativeSemiring using (power)
open import Arithmetic.CopyRestriction commutativeSemiring using (⟨_⟩⊗_)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquarePowerRestriction R using (cutoff)
open import Arithmetic.SquarePairedTarget (CommutativeRing.semiring R) using (U)
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareActionLead R as Lead
import Arithmetic.SquareSupplyRestriction commutativeSemiring as Source

private
  open CommutativeSemiring commutativeSemiring
    using (Carrier; _≈_; _*_; *-assoc; *-cong; refl; sym; trans; setoid)
  open import Tensor.Finite commutativeSemiring
    using ( Tensor; Maps; I; act; _≈ᵗ_; tail-at; _≋ᵐ_; ≋ᵐ-refl
          ; act-cong; act-scale; sum; sum-cong-≋; delta-left; *-distribʳ-sum)
  open import Tensor.Decomposition commutativeSemiring using (value)
  open import Tensor.Restriction commutativeSemiring
    using (restricts; restricts-trans)
  open import Arithmetic.CopyRestriction commutativeSemiring
    using (unit; diagonal; unit-entry; copies; labels)
  open import Arithmetic.RestrictionPower commutativeSemiring
    using (product-maps; act-product; restricts-power)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- Identity on every copy leg. The letter dimensions are not used.
  ids : ∀ m {es ds} → Maps es ds → Maps (labels m es) (labels m ds)
  ids m Maps.[] = Maps.[]
  ids m (_ Maps.∷ As) = I Maps.∷ ids m As

  -- Σ_s δ(t, s) · (δ(i, s) · v) = δ(i, t) · v.
  diag-sum : ∀ m (t i : Fin m) (v : Carrier) →
    sum {m} (λ s → I t s * (I i s * v)) ≈ I i t * v
  diag-sum m t i v = begin
    sum {m} (λ s → I t s * (I i s * v))
      ≈⟨ sum-cong-≋ {m} (λ s → sym (*-assoc (I t s) (I i s) v)) ⟩
    sum {m} (λ s → I t s * I i s * v)
      ≈⟨ sym (*-distribʳ-sum {m} v (λ s → I t s * I i s)) ⟩
    sum {m} (λ s → I t s * I i s) * v
      ≈⟨ *-cong (delta-left t (I i)) refl ⟩
    I i t * v ∎

  -- The copy identities preserve a diagonal pure tensor of one label.
  act-ids-diagonal : ∀ m {es ds} (As : Maps es ds) (i : Fin m) →
    act (ids m As) (value (diagonal ds i)) ≈ᵗ value (diagonal es i)
  act-ids-diagonal m Maps.[] i tt = refl
  act-ids-diagonal m {e ∷ₗ es} {d ∷ₗ ds} (_ Maps.∷ As) i (t , ts) = begin
    sum {m} (λ s → I t s * act (ids m As)
      (tail-at (value (diagonal (d ∷ₗ ds) i)) s) ts)
      ≈⟨ sum-cong-≋ {m} (λ s → *-cong refl
           (act-scale (ids m As) (I i s) (value (diagonal ds i)) ts)) ⟩
    sum {m} (λ s → I t s * (I i s * act (ids m As) (value (diagonal ds i)) ts))
      ≈⟨ sum-cong-≋ {m} (λ s → *-cong refl
           (*-cong refl (act-ids-diagonal m As i ts))) ⟩
    sum {m} (λ s → I t s * (I i s * value (diagonal es i) ts))
      ≈⟨ diag-sum m t i (value (diagonal es i) ts) ⟩
    I i t * value (diagonal es i) ts ∎

  -- Hence they preserve the diagonal unit, even when the letter shapes differ.
  act-ids : ∀ m {es ds} (As : Maps es ds) →
    act (ids m As) (unit m ds) ≈ᵗ unit m es
  act-ids m Maps.[] tt = refl
  act-ids m {e ∷ₗ es} {d ∷ₗ ds} (_ Maps.∷ As) (j , js) = begin
    sum {m} (λ i → I j i * act (ids m As) (tail-at (unit m (d ∷ₗ ds)) i) js)
      ≈⟨ sum-cong-≋ {m} (λ i → *-cong refl
           (act-cong {As = ids m As} ≋ᵐ-refl (λ is → unit-entry {m} {d} {ds} i is) js)) ⟩
    sum {m} (λ i → I j i * act (ids m As) (value (diagonal ds i)) js)
      ≈⟨ sum-cong-≋ {m} (λ i → *-cong refl (act-ids-diagonal m As i js)) ⟩
    sum {m} (λ i → I j i * value (diagonal es i) js)
      ≈⟨ delta-left j (λ i → value (diagonal es i) js) ⟩
    value (diagonal es j) js
      ≈⟨ sym (unit-entry {m} {e} {es} j js) ⟩
    unit m (e ∷ₗ es) (j , js) ∎

  -- Legwise: copy identity on the first factor, original matrix on the second.
  copy-maps : ∀ m {es ds} → Maps es ds →
    Maps (map (m ×ₙ_) es) (map (m ×ₙ_) ds)
  copy-maps m {es} {ds} As =
    product-maps (copies m ds) (copies m es) (ids m As) As

  act-copies : ∀ m {es ds} (As : Maps es ds) (S : Tensor ds) →
    act (copy-maps m As) (⟨ m ⟩⊗ S) ≈ᵗ ⟨ m ⟩⊗ (act As S)
  act-copies m {es} {ds} As S i =
    trans (act-product (copies m ds) (copies m es) (ids m As) As (unit m ds) S i)
      (*-cong (act-ids m As (proj₁ (unpair (copies m es) i))) refl)

  -- ⟨m⟩ ⊗ (−) is monotone for the restriction witness.
  restricts-copies : ∀ m {es ds} {S : Tensor ds} {T : Tensor es} →
    Restricts S T → Restricts (⟨ m ⟩⊗ S) (⟨ m ⟩⊗ T)
  restricts-copies m {es} {S = S} (restricts As h) =
    restricts (copy-maps m As) λ i →
      trans (act-copies m As S i)
        (*-cong refl (h (proj₂ (unpair (copies m es) i))))

-- The copy step on its own. It does not mention the copy count that the
-- five-leg witness uses, so any count can be supplied.
copy-restricts : ∀ m {es ds} {S : Tensor ds} {T : Tensor es} →
  Restricts S T → Restricts (⟨ m ⟩⊗ S) (⟨ m ⟩⊗ T)
copy-restricts = restricts-copies

module At (as : List (CommutativeRing.Carrier R)) (sep : Sep as) (n : ℕ)
          (r : Fin (length as)) (er : toℕ r ≡ 2 ×ₙ n)
          (enough : 4 ×ₙ n < length as) (w : Weight (ℕ × ℕ)) where
  private
    module X = Collapse.At as sep n r er enough w
    module Y = Lead.At as sep n r er enough w
  open X using (q; C)
  open Source.At q (length as) using (source; supply-restricts)

  -- Power the source restriction, copy both sides, then apply the five-leg witness.
  composed : ∀ k →
    Restricts (⟨ suc (k ×ₙ cutoff n) ^ 4 ⟩⊗ power (source C) k) (power (U {q}) k)
  composed k = restricts-trans (restricts-copies m powered) (Y.restricted k)
    where
    m = suc (k ×ₙ cutoff n) ^ 4
    powered = restricts-power (supply-restricts C) k
