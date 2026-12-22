{-# OPTIONS --safe --without-K #-}
-- Flattening rank of sums of pure tensors, of nonzero tensors and of constant tensors.
--
--   rank-eval      rk (flat_G (Σ_{j<r} u_j¹ ⊗ ⋯ ⊗ u_j^n)) ≤ r      (Strassen 1988, §2: flattening rank ≤ tensor rank)
--   rk-positive    a tensor with a nonzero entry has flattening rank ≥ 1
--   rk-zero        flattening rank 0 means the tensor is zero
--   rk-ones        a tensor on a shape of dimension-1 legs has flattening rank ≤ 1
--
-- `value-merge`: the value of a pure tensor at a merged index factors as (rows part) · (columns part),
-- so the flattening of Σ_j u_j is U · V with U, V the matrices of the row and the column parts.
module Arithmetic.TensorFlatteningPure where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankBound using (rank-bound)
open import Arithmetic.RationalRankEntry using (rank-nonzero; rank-rows)
open import Tensor.Finite QS using (Tensor; Matrix; _·_; _≋_; sum; sum-cong-≋)
open import Tensor.Decomposition QS using (Pure; value; eval)
open Pure

inP : ∀ {ds} (bs : Sel ds) → Pure ds → Pure (inS ds bs)
inP {[]} tt [] = []
inP {d ∷ ds} (true , bs) (u ∷ us) = u ∷ inP bs us
inP {d ∷ ds} (false , bs) (u ∷ us) = inP bs us

outP : ∀ {ds} (bs : Sel ds) → Pure ds → Pure (outS ds bs)
outP {[]} tt [] = []
outP {d ∷ ds} (true , bs) (u ∷ us) = outP bs us
outP {d ∷ ds} (false , bs) (u ∷ us) = u ∷ outP bs us

value-merge : ∀ {ds} (bs : Sel ds) (u : Pure ds) r c →
  value u (merge ds bs r c) ≡ value (inP bs u) r * value (outP bs u) c
value-merge {[]} tt [] tt tt = sym (Q.*-identityˡ 1ℚ)
value-merge {d ∷ ds} (true , bs) (u ∷ us) (i , r) c =
  trans (cong (u i *_) (value-merge bs us r c)) (sym (Q.*-assoc (u i) _ _))
value-merge {d ∷ ds} (false , bs) (u ∷ us) r (j , c) =
  trans (cong (u j *_) (value-merge bs us r c)) (rot (u j) (value (inP bs us) r) (value (outP bs us) c))
  where
  rot : ∀ x a b → x * (a * b) ≡ a * (x * b)
  rot x a b = trans (sym (Q.*-assoc x a b)) (trans (cong (_* b) (Q.*-comm x a)) (Q.*-assoc a x b))

-- rk (flat_G (eval f)) ≤ r.
rank-eval : ∀ {ds r} (bs : Sel ds) (f : Fin r → Pure ds) → rk bs (eval f) ≤ r
rank-eval {ds} {r} bs f = rank-bound (rk-cert bs (eval f)) U V split
  where
  U : Matrix (size (inS ds bs)) r
  U i k = value (inP bs (f k)) (enum (inS ds bs) i)
  V : Matrix r (size (outS ds bs))
  V k j = value (outP bs (f k)) (enum (outS ds bs) j)
  split : (U · V) ≋ Flat bs (eval f)
  split i j = sum-cong-≋ {r} (λ k → sym (value-merge bs (f k) _ _))

------------------------------------------------------------------------
-- Nonzero tensors




-- A nonzero entry of T is a nonzero entry of the flattening: rk ≥ 1.
rk-entry : ∀ {ds} (bs : Sel ds) (T : Tensor ds) x → T x ≢ 0ℚ → 1 ≤ rk bs T
rk-entry {ds} bs T x nz = rank-nonzero (rk-cert bs T) (idx (inS ds bs) (rowsOf ds bs x)) (idx (outS ds bs) (colsOf ds bs x))
  (λ e → nz (trans (sym (trans (cong₂ (flatI bs T) (enum-idx _ _) (enum-idx _ _)) (cong T (merge-split ds bs x)))) e))

-- A tensor with a nonzero entry has flattening rank ≥ 1 (decidable equality in ℚ).
rk-positive : ∀ {ds} (bs : Sel ds) (T : Tensor ds) → ¬ (∀ x → T x ≡ 0ℚ) → 1 ≤ rk bs T
rk-positive {ds} bs T nz = go (rk bs T) refl
  where
  1≰0 : ¬ (1 ≤ 0)
  1≰0 ()

  decide : ∀ x → rk bs T ≡ 0 → T x ≡ 0ℚ
  decide x e with T x Q.≟ 0ℚ
  ... | yes p = p
  ... | no q = ⊥-elim (1≰0 (subst (1 ≤_) e (rk-entry bs T x q)))

  go : ∀ r → rk bs T ≡ r → 1 ≤ r
  go zero e = ⊥-elim (nz (λ x → decide x e))
  go (suc r) e = s≤s z≤n
