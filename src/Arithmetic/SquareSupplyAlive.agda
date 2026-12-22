{-# OPTIONS --safe --without-K #-}
-- Nonvanishing of the five-leg source tensor S of Eto's Theorem 7.8.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Arithmetic.SquareSupplyTensor.At.matched reads S at a packed index with shared
-- node label ℓ on every leg and centre ℓ, ℓ as C h k. If C h k is apart from zero,
-- that one entry is apart from zero, so S C is not the zero tensor. This is the
-- nonzero witness required by SquarePreflatBound.Prices.kept : Restricts S T →
-- ¬ IsZero T → price T ≤ price S; the price inequality itself is not proved here.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSupplyAlive {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (_≈_; _≉_; 0#; sym; trans; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as PE
open import Matrix.Base semiring using (Matrix)
open import Tensor.Finite R using (Index)
open import Tensor.Zero R using (IsZero)
open import Arithmetic.SquareSupplyTensor R using (module At)

module Alive (q L : ℕ) where
  open At q L using (S; matched)

  -- The index with node label ℓ repeated on every vertex leg and doubled at the centre.
  index : (h k : Fin q) (ℓ : Fin L) →
    Index (q ℕ* L ∷ q ℕ* L ∷ q ℕ* L ∷ q ℕ* L ∷ L ℕ* L ∷ [])
  index h k ℓ = combine h ℓ , combine h ℓ , combine k ℓ , combine k ℓ , combine ℓ ℓ , tt

  -- That index reads S as C h k: the six propositional equalities of `matched` all hold by refl.
  entry : (C : Matrix q q) (h k : Fin q) (ℓ : Fin L) →
    S C (index h k ℓ) ≈ C h k
  entry C h k ℓ =
    matched C PE.refl PE.refl PE.refl PE.refl PE.refl PE.refl

  -- An entry apart from zero refutes S being the zero tensor.
  alive : (C : Matrix q q) (h k : Fin q) (ℓ : Fin L) → C h k ≉ 0# →
    ¬ IsZero (S C)
  alive C h k ℓ nz z = nz (trans (sym (entry C h k ℓ)) (z (index h k ℓ)))
