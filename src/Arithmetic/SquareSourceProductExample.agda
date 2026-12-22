{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareSourceProduct` over ℕ at q = 2 and L = 3, with
-- C = [[2, 5], [7, 3]].
--
-- The alphabet size and the wire length differ, so the vertex dimension q · L = 6
-- and the centre dimension L⁴ = 81 are distinguishable.  The star centre index
-- below is `centre (pack 0 1 2 1)`, the base-3 number 16.
--
--   `star-one`      the star entry at that centre and the node labels (0, 1, 2, 1):
--                   all four wires are diagonal, so 1;
--   `matched`       the source entry at the index map back with primary labels
--                   (0, 0, 1, 1) and those node labels is T_C(0,0,1,1) = C(0,1) = 5;
--   `factored`      the same entry read as the coefficient 5 times the star entry,
--                   an instance of `At.assembles`;
--   `star-zero`     changing the last node label from 1 to 0 breaks the fourth
--                   wire, so the star entry is 0;
--   `mismatch`      hence the source entry is 0 there, while the coefficient is
--                   unchanged: the zero comes from the star factor alone;
--   `factored-zero` `At.assembles` at the mismatched index.
module Arithmetic.SquareSourceProductExample where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin using (#_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareCentrePacking 3 using (pack)
open import Arithmetic.StarRestriction +-*-commutativeSemiring using (size; star)
open import Arithmetic.SquareRadialStar +-*-commutativeSemiring as RadialStar
open import Arithmetic.SquareSourceProduct +-*-commutativeSemiring as SourceProduct
open import Arithmetic.SquareSupplyRestriction +-*-commutativeSemiring as Restriction
open import Tensor.Index using (Index)

open RadialStar.At 3 using (legs; centre)
open SourceProduct.At 2 3 using (index; assembles)
open Restriction.At 2 3 using (source)

C : Fin 2 → Fin 2 → ℕ
C zero       zero       = 2
C zero       (suc _)    = 5
C (suc _)    zero       = 7
C (suc _)    (suc _)    = 3

-- Primary labels: h = h′ = 0 on the a-pair, k = k′ = 1 on the b-pair.
h h′ k k′ : Fin 2
h  = # 0
h′ = # 0
k  = # 1
k′ = # 1

-- The star centre index holding the wire labels (0, 1, 2, 1).
j : Fin (size legs)
j = centre (pack (# 0) (# 1) (# 2) (# 1))

-- Node labels equal to the four wire labels, and one with the last label changed.
hit miss : Index (size legs ∷ legs)
hit  = j , # 0 , # 1 , # 2 , # 1 , tt
miss = j , # 0 , # 1 , # 2 , # 0 , tt

star-one : star legs hit ≡ 1
star-one = refl

star-zero : star legs miss ≡ 0
star-zero = refl

-- The matched source entry is the coefficient C(0,1) = 5.
matched : source C (index h h′ k k′ hit) ≡ 5
matched = assembles C h h′ k k′ hit

factored : source C (index h h′ k k′ hit) ≡ 5 * star legs hit
factored = assembles C h h′ k k′ hit

-- One broken wire kills the entry, with the coefficient unchanged.
mismatch : source C (index h h′ k k′ miss) ≡ 0
mismatch = assembles C h h′ k k′ miss

factored-zero : source C (index h h′ k k′ miss) ≡ 5 * star legs miss
factored-zero = assembles C h h′ k k′ miss
