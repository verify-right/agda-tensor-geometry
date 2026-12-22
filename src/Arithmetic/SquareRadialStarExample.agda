{-# OPTIONS --safe --without-K #-}
-- Computations for `Arithmetic.SquareRadialStar` over ℕ with L = 3, checked by `refl`.
--
-- The four wires carry labels in Fin 3, so the source centre is Fin 81 and the
-- star centre is Fin (3 · (3 · (3 · (3 · 1)))) = Fin 81.  The bijection `centre`
-- sends the left-associated source packing to the right-associated star
-- encoding; on numbers both are the base-3 expansion 27·o + 9·o′ + 3·p + p′,
-- which the two tuples below exhibit at 16 = (0,1,2,1) and 59 = (2,0,1,2).
--
--   `centre-0121`, `centre-2012`  the bijection at two four-tuples;
--   `round-trip-2012`             `uncentre` undoes it;
--   `star-0121`                   the star entry at centre index 16 and legs
--                                 (0,1,2,1): all four wires agree, so 1;
--   `agrees-0121`                 `At.entry` at that index, an instance of the
--                                 entry equality with the centre moved from
--                                 last to first;
--   `mismatch-0120`              one disagreeing wire kills the entry.
module Arithmetic.SquareRadialStarExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin using (#_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareCentrePacking 3 using (pack)
open import Arithmetic.StarRestriction +-*-commutativeSemiring using (star)
open import Arithmetic.SquareRadialStar +-*-commutativeSemiring using (module At)
open At 3 using (legs; wireDeltas; centre; uncentre)

w₁ : Fin 81
w₁ = pack (# 0) (# 1) (# 2) (# 1)

w₂ : Fin 81
w₂ = pack (# 2) (# 0) (# 1) (# 2)

centre-0121 : toℕ (centre w₁) ≡ 16
centre-0121 = refl

centre-2012 : toℕ (centre w₂) ≡ 59
centre-2012 = refl

round-trip-2012 : uncentre (centre w₂) ≡ w₂
round-trip-2012 = refl

star-0121 : star legs (centre w₁ , # 0 , # 1 , # 2 , # 1 , tt) ≡ 1
star-0121 = refl

agrees-0121 : wireDeltas (# 0 , # 1 , # 2 , # 1 , w₁ , tt)
                ≡ star legs (centre w₁ , # 0 , # 1 , # 2 , # 1 , tt)
agrees-0121 = At.entry 3 (# 0) (# 1) (# 2) (# 1) w₁

mismatch-0120 : wireDeltas (# 0 , # 1 , # 2 , # 0 , w₁ , tt) ≡ 0
mismatch-0120 = refl
