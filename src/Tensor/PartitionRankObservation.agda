{-# OPTIONS --safe --without-K #-}
-- Partition rank as a typed resource observation (`Algebra.ResourceObservation`).
--
-- Objects: tensors of a fixed shape, up to pointwise equality. Grade: ℕ under addition. Witness of grade r:
-- a certificate `PR r′ T` with r′ ≤ r.
--   * `+ᵗ` is `Closed₂` with grade `+` (`PR-+`); the zero tensor is its unit (`PR-zero`); so `Additive` holds.
--   * Restriction along leg-wise matrices is `Closed₁` with the identity grade map (`PR-restrict`).
-- Not claimed: a bound for the tensor product of tensors of different shapes. Partition rank is a witness
-- length; the least length is the invariant, and it is only bounded above by `PR-+`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PartitionRankObservation {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Tensor.Index using (Shape)
open import Tensor.Finite R using (Tensor; _≈ᵗ_; Maps; act)
open import Tensor.PartitionRank R using (PR; PR-+; PR-zero; PR-cong; _+ᵗ_; 0ᵗ)
open import Tensor.PartitionRankRestrict R using (PR-restrict)
open import Algebra.PoMonoid
open import Algebra.ResourceObservation

TensorSetoid : Shape → Setoid c ℓ
TensorSetoid ds = record
  { Carrier = Tensor ds ; _≈_ = _≈ᵗ_
  ; isEquivalence = record
    { refl = λ _ → refl ; sym = λ e i → sym (e i) ; trans = λ e f i → trans (e i) (f i) } }

-- A witness of grade r is a certificate of some length r′ ≤ r.
PRObs : (ds : Shape) → Observation (TensorSetoid ds) ℕ-po _
PRObs ds = record
  { W = λ T r → Σ ℕ (λ r′ → r′ ℕ.≤ r × PR r′ T)
  ; W-cong = λ e (r′ , le , p) → r′ , le , PR-cong p e
  ; relax = λ le (r′ , le′ , p) → r′ , ℕP.≤-trans le′ le , p }

pr-cert : ∀ {ds r} {T : Tensor ds} → PR r T → Observation.W (PRObs ds) T r
pr-cert p = _ , ℕP.≤-refl , p

PR-Additive : ∀ ds → Additive (PRObs ds)
PR-Additive ds = record
  { op = _+ᵗ_ ; e = 0ᵗ
  ; op-cong = λ e f i → +-cong (e i) (f i)
  ; op-assoc = λ x y z i → +-assoc _ _ _
  ; op-idˡ = λ x i → +-identityˡ _ ; op-idʳ = λ x i → +-identityʳ _
  ; closed = record { compose = λ { (r , le , p) (r′ , le′ , p′) →
      r ℕ.+ r′ , ℕP.+-mono-≤ le le′ , PR-+ p p′ } }
  ; unit = 0 , ℕ.z≤n , PR-zero
  ; +-assoc = ℕP.+-assoc }

-- Restriction does not increase partition rank.
PR-Restriction : ∀ {es ds} (Λ : Maps es ds) → Closed₁ (PRObs ds) (PRObs es) (act Λ) (λ r → r)
PR-Restriction Λ = record { map = λ { (r , le , p) → r , le , PR-restrict Λ p } }
