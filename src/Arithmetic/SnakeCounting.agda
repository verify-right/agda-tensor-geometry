{-# OPTIONS --safe --without-K #-}
-- Snake counting: the finite, computable shadow of length additivity for finite abelian p-groups.
--
-- For a finite group G and a subgroup H, Lagrange's theorem gives |G| = |H| · [G:H] (cosets partition G into
-- [G:H] blocks of size |H|). Specialised to the chain of subgroups p^k·(ℤ/p^e) ≤ ℤ/p^e of a finite cyclic
-- p-group, the quotient (ℤ/p^e) / (p^k·ℤ/p^e) has order p^k, so
--     |ℤ/p^e| = |p^k·(ℤ/p^e)| · |(ℤ/p^e)/(p^k·ℤ/p^e)|,   i.e.   p^e = p^(e∸k) · p^k.
-- This module proves that counting identity as an actual bijection of finite sets, not only as an equation on
-- exponents: `layerStep` builds Fin (p ^ (d + e)) ↔ Fin (p ^ d) × Fin (p ^ e) from the standard-library
-- quotient–remainder bijection on `Fin`, and `subgroupQuotient` reads it as the subgroup/quotient pair of a
-- cyclic p-group. `layers↔` iterates the same step along a whole chain of exponents (a composition series), so
-- the total length (the sum of the exponents) is witnessed by a bijection with the product of the successive
-- quotients, the counting form of Jordan–Hölder length additivity for this one concrete lattice of subgroups.
--
-- This is the "numerical shadow of the snake lemma" in the sense of a finite counting statement: a chain of
-- finite abelian p-groups with |G_total| = ∏ |quotient_i|, built from Lagrange's theorem rather than from any
-- categorical snake lemma. No homomorphism, exact sequence or categorical content is formalised here; only the
-- cardinalities and the reindexing bijection between a cyclic p-group and the product of the layers of any chain
-- of subgroups.
--
-- Source: Lagrange's theorem (cosets partition a finite group into equal-size blocks); see K. Conrad, "Cosets
-- and Lagrange's theorem" (expository notes),
-- https://kconrad.math.uconn.edu/blurbs/grouptheory/coset.pdf. `Arithmetic.SaturationDefect.length-additive`
-- already proves the purely numerical shadow Σ(aᵢ+bᵢ) = Σaᵢ + Σbᵢ for Smith exponents; this module gives the
-- stronger, genuinely combinatorial form of the same fact for cyclic p-groups, as an explicit bijection on
-- `Fin`, reusing the standard-library quotient–remainder correspondence (`Data.Fin.Base.remQuot`/`combine`) and
-- its equivalence-of-finite-sets algebra (`Function.Properties.Inverse`, `Data.Product.Algebra.×-cong`) instead
-- of reproving either.
module Arithmetic.SnakeCounting where

open import Data.Nat.Base using (ℕ; _+_; _^_; _∸_; _≤_)
open import Data.Nat.Properties using (^-distribˡ-+-*; m∸n+n≡m)
open import Data.Vec.Base using (Vec; []; _∷_; sum)
open import Data.Fin.Base using (Fin; combine; remQuot) renaming (zero to fzero)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Product.Base using (_×_; _,_; uncurry)
open import Data.Product.Algebra using (×-cong)
open import Data.Unit.Base using (⊤; tt)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Function.Properties.Inverse using (↔-refl; ↔-trans)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)

------------------------------------------------------------------------
-- A single step: Fin (p ^ (d + e)) ↔ Fin (p ^ d) × Fin (p ^ e).
--
-- The quotient-remainder bijection `Data.Fin.Properties.combine-remQuot`/`remQuot-combine` already identifies
-- Fin (m * n) with Fin m × Fin n; transporting along p ^ (d + e) ≡ p ^ d * p ^ e
-- (`Data.Nat.Properties.^-distribˡ-+-*`) turns it into the additive form used for exponents.

module _ (p : ℕ) where

  layerStep : ∀ d e → Fin (p ^ (d + e)) ↔ (Fin (p ^ d) × Fin (p ^ e))
  layerStep d e =
    PE.subst (λ X → X ↔ (Fin (p ^ d) × Fin (p ^ e)))
             (PE.sym (PE.cong Fin (^-distribˡ-+-* p d e)))
             (mk↔ₛ′ (remQuot {p ^ d} (p ^ e)) (uncurry combine)
                    (λ { (i , j) → remQuot-combine i j })
                    (combine-remQuot {p ^ d} (p ^ e)))

  -- The subgroup/quotient reading: for k ≤ e, the subgroup p^k·(ℤ/p^e) has order p^(e∸k) and the quotient has
  -- order p^k.
  subgroupQuotient : ∀ k e → k ≤ e → Fin (p ^ e) ↔ (Fin (p ^ (e ∸ k)) × Fin (p ^ k))
  subgroupQuotient k e k≤e =
    PE.subst (λ n → Fin (p ^ n) ↔ (Fin (p ^ (e ∸ k)) × Fin (p ^ k))) (m∸n+n≡m k≤e) (layerStep (e ∸ k) k)

  ------------------------------------------------------------------------
  -- A whole chain of exponents (a composition series of a cyclic p-group), iterating `layerStep`.

  -- The product of the layers of a chain of exponents d₁, …, dₘ.
  Layers : ∀ {m} → Vec ℕ m → Set
  Layers []       = ⊤
  Layers (d ∷ ds) = Fin (p ^ d) × Layers ds

  Fin1↔⊤ : Fin (p ^ 0) ↔ ⊤
  Fin1↔⊤ = mk↔ₛ′ (λ (_ : Fin (p ^ 0)) → tt) (λ (_ : ⊤) → fzero) (λ { tt → refl }) (λ { fzero → refl })

  -- Total length = sum of the layer lengths: the cardinality of a cyclic p-group of order p ^ (Σ dᵢ) is the
  -- bijection with the product of the orders p ^ d₁, …, p ^ dₘ of the successive quotients of any chain of
  -- subgroups with those exponents.
  layers↔ : ∀ {m} (ds : Vec ℕ m) → Fin (p ^ sum ds) ↔ Layers ds
  layers↔ []       = Fin1↔⊤
  layers↔ (d ∷ ds) = ↔-trans (layerStep d (sum ds)) (×-cong ↔-refl (layers↔ ds))
