{-# OPTIONS --safe --without-K #-}

-- Fixing the first leg gives b common blocks. Moving it from columns
-- to rows stacks the same blocks vertically instead of horizontally.
module Arithmetic.TensorFlatteningMove where

open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRankBlocks using (rank-row-blocks; rank-col-blocks)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (_∷_)
open import Data.Nat.Base using (ℕ; _≤_; _*_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong₂)
open import Tensor.Finite QS using (Tensor)

-- Both inequalities are meaningful even if the dimension or a rank is zero.
Bounds : ℕ → ℕ → ℕ → Set
Bounds b r s = s ≤ b * r × r ≤ b * s

rk-move-front : ∀ b {ds} (cs : Sel ds) (T : Tensor (b ∷ ds)) →
  Bounds b (rk (false , cs) T) (rk (true , cs) T)
rk-move-front b {ds} cs T =
  rank-row-blocks (rk-cert col T) (rk-cert row T) (tag rs) (drop rs) (insert ss) forward ,
  rank-col-blocks (rk-cert row T) (rk-cert col T) (tag ss) (insert rs) (drop ss) backward
  where
  row col : Sel (b ∷ ds)
  row = true , cs
  col = false , cs
  rs = inS ds cs
  ss = outS ds cs

  tag : ∀ xs → Fin (size (b ∷ xs)) → Fin b
  tag xs i = proj₁ (enum (b ∷ xs) i)

  drop : ∀ xs → Fin (size (b ∷ xs)) → Fin (size xs)
  drop xs i = idx xs (proj₂ (enum (b ∷ xs) i))

  insert : ∀ xs → Fin b → Fin (size xs) → Fin (size (b ∷ xs))
  insert xs t i = idx (b ∷ xs) (t , enum xs i)

  forward : ∀ i j → Flat row T i j ≡ Flat col T (drop rs i) (insert ss (tag rs i) j)
  forward i j = sym (cong₂ (flatI col T)
    (enum-idx rs (proj₂ (enum (b ∷ rs) i)))
    (enum-idx (b ∷ ss) (tag rs i , enum ss j)))

  backward : ∀ i j → Flat col T i j ≡ Flat row T (insert rs (tag ss j) i) (drop ss j)
  backward i j = sym (cong₂ (flatI row T)
    (enum-idx (b ∷ rs) (tag ss j , enum rs i))
    (enum-idx ss (proj₂ (enum (b ∷ ss) j))))
