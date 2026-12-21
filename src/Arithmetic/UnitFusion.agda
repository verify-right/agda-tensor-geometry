{-# OPTIONS --safe --without-K #-}
-- Contraction of two diagonal units on a common label.
--
-- For an alphabet of size q and an external shape ds, Δ q ds is
-- CopyRestriction.unit q ds. Each leg has alphabet q. Its value is the
-- product of identity-matrix entries of one common label.
--
-- Summing that label out of Δ q (q ∷ xs) and Δ q (q ∷ ys) leaves
-- Δ q (xs ++ ys). Unit-entry removes the shared leg, and the two pure
-- diagonal values concatenate along the external indices. The alphabet
-- may be empty, and either external shape may be empty. With no external
-- legs the contracted value is the scalar q × 1#.
--
-- The argument is the coefficient semiring of CopyRestriction. No new
-- categorical interface is used.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.UnitFusion {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([] ; _∷_ ; _++_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Matrix.Base semiring using (I; sum; sum-cong-≋)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R using (Tensor; Shape; Index)
open import Tensor.Decomposition R as D using (value)
open import Arithmetic.CopyRestriction R using (unit; labels; diagonal; unit-entry)

-- The diagonal unit on the external legs ds.
Δ : ∀ q ds → Tensor (labels q ds)
Δ q ds = unit q ds

-- The closed scalar is q copies of 1#.
scalar : ∀ q → Δ q [] tt ≈ q × 1#
scalar q = sum-replicate q {1#}

-- External indices, concatenated in the order of the shapes.
append : ∀ {q} xs ys → Index (labels q xs) → Index (labels q ys) →
  Index (labels q (xs ++ ys))
append []       ys x        y = y
append (d ∷ xs) ys (i , is) y = i , append xs ys is y

-- Pure tensors, concatenated in the same order.
glue : ∀ {q} xs ys → D.Pure (labels q xs) → D.Pure (labels q ys) →
  D.Pure (labels q (xs ++ ys))
glue []       ys D.[]        v = v
glue (d ∷ xs) ys (u D.∷ us) v = u D.∷ glue xs ys us v

glue-value : ∀ {q} xs ys (u : D.Pure (labels q xs)) (v : D.Pure (labels q ys))
  (x : Index (labels q xs)) (y : Index (labels q ys)) →
  value (glue xs ys u v) (append xs ys x y) ≈ value u x * value v y
glue-value [] ys D.[] v tt y = sym (*-identityˡ (value v y))
glue-value (d ∷ xs) ys (u D.∷ us) v (i , is) y =
  trans (*-cong refl (glue-value xs ys us v is y))
        (sym (*-assoc (u i) (value us is) (value v y)))

-- The diagonal of a concatenated shape is the concatenation of the diagonals.
diag-glue : ∀ {q} xs ys (i : Fin q) →
  diagonal (xs ++ ys) i ≡ glue xs ys (diagonal xs i) (diagonal ys i)
diag-glue []       ys i = PE.refl
diag-glue (d ∷ xs) ys i = cong (λ us → I i D.∷ us) (diag-glue xs ys i)

diag-value : ∀ {q} xs ys (i : Fin q)
  (x : Index (labels q xs)) (y : Index (labels q ys)) →
  value (diagonal (xs ++ ys) i) (append xs ys x y) ≈
  value (diagonal xs i) x * value (diagonal ys i) y
diag-value xs ys i x y =
  trans (reflexive (cong (λ p → value p (append xs ys x y)) (diag-glue xs ys i)))
        (glue-value xs ys (diagonal xs i) (diagonal ys i) x y)

-- Σᵢ Δ(i, x) Δ(i, y) ≈ Δ(x, y).
contracted : ∀ q xs ys (x : Index (labels q xs)) (y : Index (labels q ys)) →
  sum {q} (λ i → Δ q (q ∷ xs) (i , x) * Δ q (q ∷ ys) (i , y)) ≈
  Δ q (xs ++ ys) (append xs ys x y)
contracted q xs ys x y = begin
  sum {q} (λ i → unit q (q ∷ xs) (i , x) * unit q (q ∷ ys) (i , y))
    ≈⟨ sum-cong-≋ {q} (λ i →
         *-cong (unit-entry {q} {q} {xs} i x) (unit-entry {q} {q} {ys} i y)) ⟩
  sum {q} (λ i → value (diagonal xs i) x * value (diagonal ys i) y)
    ≈⟨ sum-cong-≋ {q} (λ i → sym (diag-value xs ys i x y)) ⟩
  Δ q (xs ++ ys) (append xs ys x y) ∎

-- No external legs: the sum of the two one-leg units is q × 1#.
closed : ∀ q →
  sum {q} (λ i → Δ q (q ∷ []) (i , tt) * Δ q (q ∷ []) (i , tt)) ≈ q × 1#
closed q = trans (contracted q [] [] tt tt) (scalar q)
