{-# OPTIONS --safe --without-K #-}
-- The singleton-at-end instance of Arithmetic.SquarePriceTransport, applied
-- to the paired target of Arithmetic.SquarePairedTarget.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- SquarePairedTarget.U has legs a, a′, b, b′, O, with each vertex leg of
-- dimension q · q and O a singleton. Its four-leg restriction is the tensor
-- of the two identity factors on a, a′ and on b, b′. Adjoining O to that
-- four-leg tensor by Adjoin.at-end-4 puts the fresh leg at position
-- `fresh (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) []`, i.e. at the site `y (fresh …)`; the
-- four vertex legs keep the sites `y ∘ skip (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) []`.
-- A matched index (both pairs equal) gives the nonzero entry `at-end-4`
-- requires, reusing SquarePairedTarget.one.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.List.Base using (_∷_; []; _++_; length)
open import Data.Fin.Base using (Fin; zero; suc; combine)
import Tensor.Finite

module Arithmetic.SquareSingletonPrice
  {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open Tensor.Finite R using (Tensor))
  {p a b} {P : Set p} {C : Set a} (_~_ : C → C → Set b)
  (ref : ∀ {x} → x ~ x) (chain : ∀ {x y z} → x ~ y → y ~ z → x ~ z)
  (price : ∀ {ds} → (Fin (length ds) → P) → Tensor ds → C) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; 0#; 1#; semiring; sym; trans)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Index using (Shape; Index)
open import Matrix.Base semiring using (I)
open import Arithmetic.SquarePairedTarget semiring using (output; one)
open import Arithmetic.SquarePriceTransport R using (splice; skip; fresh; module Placed)

open Placed _~_ ref chain price using (Adjoin)

------------------------------------------------------------------------
-- The four-leg shape and the tensor of the two identity factors

vertices : ℕ → Shape
vertices q = (q · q) ∷ (q · q) ∷ (q · q) ∷ (q · q) ∷ []

vertexTensor : ∀ q → Tensor (vertices q)
vertexTensor q (xa , xa′ , xb , xb′ , tt) = I xa xa′ * I xb xb′

-- Adjoining the singleton at O recovers exactly the five-leg shape of U.
output-is-adjoined : ∀ q → vertices q ++ 1 ∷ [] ≡ output q
output-is-adjoined q = refl

-- The centre leg sits at the last position among the five sites, whatever
-- the vertex dimensions are: `y (fresh (vertices q) [])`.
O-position : ∀ q → fresh (vertices q) [] ≡ suc (suc (suc (suc zero)))
O-position q = refl

------------------------------------------------------------------------
-- A matched index is nonzero: SquarePairedTarget.one, read at the four-leg
-- tensor instead of at U — the two agree at a matched index since `one`
-- ignores the singleton coordinate.

matched-nonzero : ∀ {q} (α α′ β β′ : Fin q) → ¬ (1# ≈ 0#) →
  ¬ (vertexTensor q (combine α α′ , combine α α′ , combine β β′ , combine β β′ , tt) ≈ 0#)
matched-nonzero {q} α α′ β β′ nontrivial eq = nontrivial
  (trans (sym (one α α′ β β′ zero)) eq)

------------------------------------------------------------------------
-- The singleton-at-end instance for the paired target's four-leg restriction

singleton-at-O : (adj : Adjoin) → ¬ (1# ≈ 0#) →
  ∀ q (α α′ β β′ : Fin q) (y : Fin 5 → P) →
  price y (splice (vertices q) [] (vertexTensor q)) ~
  price (y ∘ skip (vertices q) []) (vertexTensor q)
singleton-at-O adj nontrivial q α α′ β β′ y =
  Adjoin.at-end-4 adj (vertexTensor q)
    (combine α α′ , combine α α′ , combine β β′ , combine β β′ , tt)
    (matched-nonzero α α′ β β′ nontrivial) y
