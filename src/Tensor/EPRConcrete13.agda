{-# OPTIONS --safe --without-K #-}
-- EPR tensors on legs (0,2) of 3-leg tensors, as a concrete `EPRFamily` (companion of `Tensor.EPRConcrete`,
-- which covers legs (0,1)).
--
-- E m has shape (m, 1, m) and entry I a c on legs 0 and 2 (`Arithmetic.PairwiseWitness.E₁₃`).
-- The laws are the same index substitutions as for legs (0,1), with the unit leg in the middle:
--   E-mono  m ≤ n : inject≤ on legs 0 and 2;   E-mul(⁻) : identity on Fin (m·n), constant zero on leg 1;
--   E-one(⁻) : E 1 and ⟨1⟩ are the constant tensor 1 on Fin 1 legs.
-- A leg permutation is not a restriction (it is not given by a matrix on each leg), so legs (0,1) and (0,2)
-- need separate families.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.EPRConcrete13 (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_) renaming (_*_ to _×ₙ_)
open import Data.Vec.Base using (Vec; toList; replicate; zipWith)
import Data.Vec.Base as V
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin; zero; remQuot; inject≤)
open import Data.Fin.Properties using (combine-remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts; restricts-trans)
open import Tensor.Reindex R using (Legs; []; _∷_; at; restricts-along)
open import Arithmetic.CopyRestriction R using (unit; labels)
open import Arithmetic.UnitReindex R using (I-inject; unit-one)
open import Arithmetic.TensorKronLaws R using (K)
open import Matrix.Base semiring using (I)
open import Matrix.Kronecker R using (I-combine)
open import Tensor.RestrictionAlgebraConcrete R
open import Tensor.EPRGrowth using (EPRFamily)
open import Arithmetic.PairwiseWitness R using (E₁₃)

dims : ℕ → Vec ℕ 3
dims m = m V.∷ 1 V.∷ m V.∷ V.[]

private
  I-one : (a b : Fin 1) → I a b ≈ 1#
  I-one zero zero = refl

  I-split : ∀ {m n} (i i′ : Fin (m ×ₙ n)) →
    I i i′ ≈ I (proj₁ (remQuot {m} n i)) (proj₁ (remQuot {m} n i′)) * I (proj₂ (remQuot {m} n i)) (proj₂ (remQuot {m} n i′))
  I-split {m} {n} i i′ =
    trans (reflexive (E.cong₂ I (E.sym (combine-remQuot {m} n i)) (E.sym (combine-remQuot {m} n i′))))
          (I-combine {m} {n} _ _ _ _)

  Eo : ℕ → Obj 3
  Eo m = dims m , E₁₃ m

  mono : ∀ {m n} → m ≤ n → Restricts (E₁₃ n) (E₁₃ m)
  mono p = restricts-along ((λ i → inject≤ i p) ∷ (λ i → i) ∷ (λ i → inject≤ i p) ∷ [])
    (λ { (a , _ , c , tt) → reflexive (I-inject p a c) })

  mul : ∀ m n → Restricts (E₁₃ (m ×ₙ n)) (K (dims m) (dims n) (E₁₃ m) (E₁₃ n))
  mul m n = restricts-along ((λ i → i) ∷ (λ _ → zero) ∷ (λ i → i) ∷ []) (λ { (a , _ , c , tt) → I-split {m} {n} a c })

  mul⁻ : ∀ m n → Restricts (K (dims m) (dims n) (E₁₃ m) (E₁₃ n)) (E₁₃ (m ×ₙ n))
  mul⁻ m n = restricts-along ((λ i → i) ∷ (λ _ → zero) ∷ (λ i → i) ∷ []) (λ { (a , _ , c , tt) → sym (I-split {m} {n} a c) })

  one-core : Restricts (unit 1 (toList (replicate 3 1))) (E₁₃ 1)
  one-core = restricts-along ((λ _ → zero) ∷ (λ _ → zero) ∷ (λ _ → zero) ∷ [])
    (λ x → trans (unit-one 1 (toList (replicate 2 1)) (at ((λ _ → zero) ∷ (λ _ → zero) ∷ (λ _ → zero) ∷ []) x))
                 (sym (I-one (proj₁ x) (proj₁ (proj₂ (proj₂ x))))))

  one-core⁻ : Restricts (E₁₃ 1) (unit 1 (toList (replicate 3 1)))
  one-core⁻ = restricts-along ((λ _ → zero) ∷ (λ _ → zero) ∷ (λ _ → zero) ∷ [])
    (λ x → trans (I-one zero zero) (sym (unit-one 1 (toList (replicate 2 1)) x)))

  one : Restricts (Δ 2 1) (E₁₃ 1)
  one = restricts-trans (cast← (labels-replicate 3 1 1) (unit 1 (base 2))) one-core

  one⁻ : Restricts (E₁₃ 1) (Δ 2 1)
  one⁻ = restricts-trans one-core⁻ (cast→ (labels-replicate 3 1 1) (unit 1 (base 2)))

-- The EPR family on legs (0,2) of 3-leg tensors.
eprFamily13 : EPRFamily (tensorAlgebra 2)
eprFamily13 = record
  { E = Eo ; E-mono = mono ; E-mul = mul ; E-mul⁻ = mul⁻ ; E-one = one ; E-one⁻ = one⁻ }
