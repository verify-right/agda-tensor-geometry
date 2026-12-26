{-# OPTIONS --safe --without-K #-}
-- The Kronecker product commutes up to the perfect-shuffle permutation of rows and columns.
--
-- Indices of A ⊗ B are pairs (x, y) packed by `combine` into Fin (m * p).  The shuffle
-- (x, y) ↦ (y, x) is a bijection `shuffle : Bij (m * p) (p * m)`, and
--   (A ⊗ B) i j ≡ (B ⊗ A) (shuffle i) (shuffle j)        (`kron-shuffle`)
-- because A i j * B k l = B k l * A i j.  Together with `Tensor.RankPermutation.rank-perm`
-- this gives rank (A ⊗ B) = rank (B ⊗ A).
-- Reference: R. A. Horn, C. R. Johnson, Topics in Matrix Analysis, CUP 1991, §4.3
-- (permutation matrices relating A ⊗ B and B ⊗ A).
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.KroneckerShuffle {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; _*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Matrix.Kronecker R as KR
open CommutativeSemiring R using (*-comm; Carrier; _≈_) renaming (trans to trans′; sym to ≈-sym; reflexive to ≈-reflexive)

record Bij (m n : ℕ) : Set where
  field
    to   : Fin m → Fin n
    from : Fin n → Fin m
    from∘to : ∀ i → from (to i) ≡ i
    to∘from : ∀ j → to (from j) ≡ j

swapIx : ∀ m p → Fin (m * p) → Fin (p * m)
swapIx m p i = combine (proj₂ (remQuot {m} p i)) (proj₁ (remQuot {m} p i))

swapIx-combine : ∀ {m p} (x : Fin m) (y : Fin p) → swapIx m p (combine x y) ≡ combine y x
swapIx-combine {m} {p} x y = cong₂ (λ a b → combine b a) (cong proj₁ (remQuot-combine {m} {p} x y)) (cong proj₂ (remQuot-combine {m} {p} x y))

shuffle : ∀ m p → Bij (m * p) (p * m)
shuffle m p = record
  { to = swapIx m p
  ; from = swapIx p m
  ; from∘to = inv m p
  ; to∘from = inv p m
  }
  where
  inv : ∀ m p (i : Fin (m * p)) → swapIx p m (swapIx m p i) ≡ i
  inv m p i = trans (swapIx-combine (proj₂ (remQuot {m} p i)) (proj₁ (remQuot {m} p i))) (combine-remQuot {m} p i)

-- Entries of A ⊗ B and B ⊗ A correspond under the shuffle.
kron-shuffle : ∀ {m n p r} (A : KR.Matrix m n) (B : KR.Matrix p r) i j →
  (A KR.⊗ B) i j ≈ (B KR.⊗ A) (swapIx m p i) (swapIx n r j)
kron-shuffle {m} {n} {p} {r} A B i j =
  trans′ (≈-reflexive (sym (cong₂ (A KR.⊗ B) (combine-remQuot {m} p i) (combine-remQuot {n} r j))))
   (trans′ (≈-reflexive (KR.entry A B x y u v))
    (trans′ (*-comm _ _)
     (≈-sym (≈-reflexive (KR.entry B A u v x y)))))
  where
  x = proj₁ (remQuot {m} p i); u = proj₂ (remQuot {m} p i)
  y = proj₁ (remQuot {n} r j); v = proj₂ (remQuot {n} r j)
