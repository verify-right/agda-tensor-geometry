{-# OPTIONS --safe --without-K #-}
-- The direct sum of diagonal tensors: ⟨m⟩ ⊕ ⟨n⟩ = ⟨m+n⟩.
--
-- ⟨m⟩ = Σ_{i<m} eᵢ ⊗ ⋯ ⊗ eᵢ (`Arithmetic.CopyRestriction.unit`) is the sum of the m terms
-- `diagonal ds i`.  The leg embeddings `left` and `right` of `Tensor.Legwise.Ops.direct`
-- carry the i-th term of ⟨m⟩ to the i-th term of ⟨m+n⟩ and the j-th term of ⟨n⟩ to the (m+j)-th
-- term (`diagonal-left`, `diagonal-right`).  Since `act` is additive over the sum of terms,
--     direct z ⟨m⟩ ⟨n⟩ ≈ ⟨m+n⟩                                        (`unit-direct`)
-- on every shape ds, with z the legwise sum of the shapes `labels m ds`, `labels n ds`.
-- The statement holds for every shape, including zero legs, where ⟨m⟩ = m·1.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.DirectSumUnit {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.List.Base as List using (List)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (direct; left; right)
open import Tensor.Decomposition R using (value; eval; transform; transform-law)
open import Arithmetic.CopyRestriction R using (unit; labels; diagonal)
open import Tensor.DirectSumRestriction R using (hd; left-ll; left-rl; right-ll; right-rl; sum-null)
open import Matrix.IdentityBlocks semiring using (I-ll; I-rr; I-lr; I-rl)
open import Freyd.Cokernel semiring using (sum-split)
open import Matrix.BlockCat semiring using (fin-cases)

-- The legwise sum of the shapes `labels m ds` and `labels n ds`.
zlab : ∀ m n ds → Zip _+ₙ_ (labels m ds) (labels n ds) (labels (m +ₙ n) ds)
zlab m n List.[]       = end
zlab m n (d List.∷ ds) = leg (zlab m n ds)

diagonal-left : ∀ {m} n ds (a : Fin m) →
  value (diagonal ds (a ↑ˡ n)) ≈ᵗ value (transform (left (zlab m n ds)) (diagonal ds a))
diagonal-left n List.[]       a tt       = refl
diagonal-left {m} n (d List.∷ ds) a (j , js) = *-cong (sym (leg-I j)) (diagonal-left n ds a js)
  where
  z : Zip _+ₙ_ (labels m ds) (labels n ds) (labels (m +ₙ n) ds)
  z = zlab m n ds
  leg-I : ∀ j → sum {m} (λ l → hd (left (leg {d = m} {e = n} z)) j l * I a l) ≈ I (a ↑ˡ n) j
  leg-I = fin-cases m n (λ j → sum {m} (λ l → hd (left (leg {d = m} {e = n} z)) j l * I a l) ≈ I (a ↑ˡ n) j)
    (λ b → trans (sum-cong-≋ {m} (λ l → *-cong (left-ll {m} {n} z b l) refl))
             (trans (delta-left b (λ l → I a l)) (sym (I-ll n a b))))
    (λ y → trans (sum-null m _ (λ l → trans (*-cong (left-rl {m} {n} z y l) refl) (zeroˡ _)))
             (sym (I-lr n a y)))

diagonal-right : ∀ m {n} ds (b : Fin n) →
  value (diagonal ds (m ↑ʳ b)) ≈ᵗ value (transform (right (zlab m n ds)) (diagonal ds b))
diagonal-right m List.[]       b tt       = refl
diagonal-right m {n} (d List.∷ ds) b (j , js) = *-cong (sym (leg-I j)) (diagonal-right m ds b js)
  where
  z : Zip _+ₙ_ (labels m ds) (labels n ds) (labels (m +ₙ n) ds)
  z = zlab m n ds
  leg-I : ∀ j → sum {n} (λ l → hd (right (leg {d = m} {e = n} z)) j l * I b l) ≈ I (m ↑ʳ b) j
  leg-I = fin-cases m n (λ j → sum {n} (λ l → hd (right (leg {d = m} {e = n} z)) j l * I b l) ≈ I (m ↑ʳ b) j)
    (λ a → trans (sum-null n _ (λ l → trans (*-cong (right-ll {m} {n} z a l) refl) (zeroˡ _)))
             (sym (I-rl n a b)))
    (λ y → trans (sum-cong-≋ {n} (λ l → *-cong (right-rl {m} {n} z y l) refl))
             (trans (delta-left y (λ l → I b l)) (sym (I-rr m b y))))

-- ⟨m+n⟩ is the direct sum of ⟨m⟩ and ⟨n⟩.
unit-direct : ∀ m n ds → unit (m +ₙ n) ds ≈ᵗ direct (zlab m n ds) (unit m ds) (unit n ds)
unit-direct m n ds x = begin
  sum {m +ₙ n} (λ k → value (diagonal ds k) x)
    ≈⟨ sum-split m n (λ k → value (diagonal ds k) x) ⟩
  sum {m} (λ a → value (diagonal ds (a ↑ˡ n)) x) + sum {n} (λ b → value (diagonal ds (m ↑ʳ b)) x)
    ≈⟨ +-cong (sum-cong-≋ {m} (λ a → diagonal-left n ds a x)) (sum-cong-≋ {n} (λ b → diagonal-right m ds b x)) ⟩
  sum {m} (λ a → value (transform L (diagonal ds a)) x) + sum {n} (λ b → value (transform Rt (diagonal ds b)) x)
    ≈⟨ +-cong (sum-cong-≋ {m} (λ a → transform-law L (diagonal ds a) x))
              (sum-cong-≋ {n} (λ b → transform-law Rt (diagonal ds b) x)) ⟩
  sum {m} (λ a → act L (value (diagonal ds a)) x) + sum {n} (λ b → act Rt (value (diagonal ds b)) x)
    ≈⟨ +-cong (sym (act-sum L (λ a → value (diagonal ds a)) x)) (sym (act-sum Rt (λ b → value (diagonal ds b)) x)) ⟩
  act L (unit m ds) x + act Rt (unit n ds) x ∎
  where
  L  = left (zlab m n ds)
  Rt = right (zlab m n ds)
