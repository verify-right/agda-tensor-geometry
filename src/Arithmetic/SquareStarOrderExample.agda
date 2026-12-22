{-# OPTIONS --safe --without-K #-}
-- Computations for `Arithmetic.SquareStarOrder` over ℕ with L = 3, checked by `refl`.
--
-- With four wires of dimension 3 the star centre is Fin 81, so the centre-first
-- shape is 81 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [] and the centre-last shape is
-- 3 ∷ 3 ∷ 3 ∷ 3 ∷ 81 ∷ [].
--
--   `pos-cycle`        the leg permutation, listed at all five positions;
--   `write-0121`       the induced index map on the centre-last index whose
--                      four vertex labels are (0, 1, 2, 1): the centre index
--                      moves from position 4 to position 0;
--   `starLast-0121`    one entry of the reordered star, at centre index 16 and
--                      vertex labels (0, 1, 2, 1): all four wires agree, so 1;
--   `agrees-0121`      `At.entry-centre` at that index;
--   `recovers-0121`    `At.entry-uncentre` at the same index;
--   `mismatch-0120`    changing one vertex label kills the entry.
module Arithmetic.SquareStarOrderExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin using (#_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareCentrePacking 3 using (pack)
import Arithmetic.SquareRadialStar +-*-commutativeSemiring as Radial
import Arithmetic.SquareStarOrder +-*-commutativeSemiring as Order
open Order.At 3 using (pos; write; starLast; entry-centre; entry-uncentre)
open Radial.At 3 using (wireDeltas; centre; uncentre)

-- The four centre labels (0, 1, 2, 1), packed in the source order.
w₁ : Fin 81
w₁ = pack (# 0) (# 1) (# 2) (# 1)

pos-cycle : (toℕ (pos (# 0)) ≡ 1) × (toℕ (pos (# 1)) ≡ 2) × (toℕ (pos (# 2)) ≡ 3)
          × (toℕ (pos (# 3)) ≡ 4) × (toℕ (pos (# 4)) ≡ 0)
pos-cycle = refl , refl , refl , refl , refl

write-0121 : write (# 0 , # 1 , # 2 , # 1 , centre w₁ , tt)
               ≡ (centre w₁ , # 0 , # 1 , # 2 , # 1 , tt)
write-0121 = refl

starLast-0121 : starLast (# 0 , # 1 , # 2 , # 1 , centre w₁ , tt) ≡ 1
starLast-0121 = refl

agrees-0121 : wireDeltas (# 0 , # 1 , # 2 , # 1 , w₁ , tt)
                ≡ starLast (# 0 , # 1 , # 2 , # 1 , centre w₁ , tt)
agrees-0121 = entry-centre (# 0) (# 1) (# 2) (# 1) w₁

recovers-0121 : starLast (# 0 , # 1 , # 2 , # 1 , centre w₁ , tt)
                  ≡ wireDeltas (# 0 , # 1 , # 2 , # 1 , uncentre (centre w₁) , tt)
recovers-0121 = entry-uncentre (# 0) (# 1) (# 2) (# 1) (centre w₁)

mismatch-0120 : starLast (# 0 , # 1 , # 2 , # 0 , centre w₁ , tt) ≡ 0
mismatch-0120 = refl
