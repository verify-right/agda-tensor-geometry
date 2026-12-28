{-# OPTIONS --safe --without-K #-}
-- EPR tensors on legs (0,1) of tensors with j+2 legs, as a concrete `EPRFamily`.
--
-- E m has shape (m, m, 1, …, 1) and entry I a b, the m×m identity matrix, on legs 0 and 1.
-- E m ⊠ E n has shape (m·n, m·n, 1, …, 1), and its entries agree with those of E (m·n) under
-- Fin (m·n) = Fin m × Fin n on legs 0 and 1 only (`Matrix.Kronecker.I-combine`).
-- Each law is a restriction by substitution of indices (`Tensor.Reindex.restricts-along`):
--   E-mono     m ≤ n: inject≤ on legs 0 and 1 (`Arithmetic.UnitReindex.I-inject`);
--   E-mul(⁻)   identity on Fin (m·n) and the constant map zero on the unit legs;
--   E-one(⁻)   E 1 and ⟨1⟩ are the constant tensor 1 on Fin 1 legs.
-- The ambient algebra is `Tensor.RestrictionAlgebraConcrete.tensorAlgebra` on j+2 legs.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.EPRConcrete (R : CommutativeSemiring lzero lzero) where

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

-- Shape (m, m, 1, …, 1) with j unit legs, and the EPR tensor of size m on its first two legs.
dims : ℕ → ∀ j → Vec ℕ (suc (suc j))
dims m j = m V.∷ m V.∷ replicate j 1

EPR : ∀ j m → Tensor (toList (dims m j))
EPR j m (a , b , _) = I a b

private
  idFn : ∀ ds → Legs ds ds
  idFn []       = []
  idFn (d ∷ ds) = (λ i → i) ∷ idFn ds

  -- Constant zero maps between the unit legs and their relabellings.
  zA : ∀ j → Legs (toList (replicate j 1)) (toList (zipWith _×ₙ_ (replicate j 1) (replicate j 1)))
  zA zero    = []
  zA (suc j) = (λ _ → zero) ∷ zA j

  zB : ∀ j → Legs (toList (zipWith _×ₙ_ (replicate j 1) (replicate j 1))) (toList (replicate j 1))
  zB zero    = []
  zB (suc j) = (λ _ → zero) ∷ zB j

  zC : ∀ j → Legs (toList (replicate j 1)) (labels 1 (toList (replicate j 1)))
  zC zero    = []
  zC (suc j) = (λ _ → zero) ∷ zC j

  zD : ∀ j → Legs (labels 1 (toList (replicate j 1))) (toList (replicate j 1))
  zD zero    = []
  zD (suc j) = (λ _ → zero) ∷ zD j

  I-one : (a b : Fin 1) → I a b ≈ 1#
  I-one zero zero = refl

  -- Fin (m·n) = Fin m × Fin n turns the identity matrix into a product of identity matrices.
  I-split : ∀ {m n} (i i′ : Fin (m ×ₙ n)) →
    I i i′ ≈ I (proj₁ (remQuot {m} n i)) (proj₁ (remQuot {m} n i′)) * I (proj₂ (remQuot {m} n i)) (proj₂ (remQuot {m} n i′))
  I-split {m} {n} i i′ =
    trans (reflexive (E.cong₂ I (E.sym (combine-remQuot {m} n i)) (E.sym (combine-remQuot {m} n i′))))
          (I-combine {m} {n} _ _ _ _)

  Eo : ∀ j m → Obj (suc (suc j))
  Eo j m = dims m j , EPR j m

  mono : ∀ j {m n} → m ≤ n → Restricts (EPR j n) (EPR j m)
  mono j p = restricts-along ((λ i → inject≤ i p) ∷ ((λ i → inject≤ i p) ∷ idFn _))
    (λ { (a , b , _) → reflexive (I-inject p a b) })

  mul : ∀ j m n → Restricts (EPR j (m ×ₙ n)) (K (dims m j) (dims n j) (EPR j m) (EPR j n))
  mul j m n = restricts-along ((λ i → i) ∷ ((λ i → i) ∷ zB j)) (λ { (a , b , _) → I-split {m} {n} a b })

  mul⁻ : ∀ j m n → Restricts (K (dims m j) (dims n j) (EPR j m) (EPR j n)) (EPR j (m ×ₙ n))
  mul⁻ j m n = restricts-along ((λ i → i) ∷ ((λ i → i) ∷ zA j)) (λ { (a , b , _) → sym (I-split {m} {n} a b) })

  Fz : ∀ j → Legs (toList (dims 1 j)) (labels 1 (toList (replicate (suc (suc j)) 1)))
  Fz j = (λ _ → zero) ∷ ((λ _ → zero) ∷ zC j)

  Fz⁻ : ∀ j → Legs (labels 1 (toList (replicate (suc (suc j)) 1))) (toList (dims 1 j))
  Fz⁻ j = (λ _ → zero) ∷ ((λ _ → zero) ∷ zD j)

  one-core : ∀ j → Restricts (unit 1 (base (suc j))) (EPR j 1)
  one-core j = restricts-along (Fz j)
    (λ x → trans (unit-one 1 (toList (replicate (suc j) 1)) (at (Fz j) x)) (sym (I-one (proj₁ x) (proj₁ (proj₂ x)))))

  one-core⁻ : ∀ j → Restricts (EPR j 1) (unit 1 (base (suc j)))
  one-core⁻ j = restricts-along (Fz⁻ j)
    (λ x → trans (I-one zero zero) (sym (unit-one 1 (toList (replicate (suc j) 1)) x)))

  one : ∀ j → Restricts (Δ (suc j) 1) (EPR j 1)
  one j = restricts-trans (cast← (labels-replicate (suc (suc j)) 1 1) (unit 1 (base (suc j)))) (one-core j)

  one⁻ : ∀ j → Restricts (EPR j 1) (Δ (suc j) 1)
  one⁻ j = restricts-trans (one-core⁻ j) (cast→ (labels-replicate (suc (suc j)) 1 1) (unit 1 (base (suc j))))

-- The EPR family on legs (0,1) of tensors with j+2 legs.
eprFamily : ∀ j → EPRFamily (tensorAlgebra (suc j))
eprFamily j = record
  { E = Eo j
  ; E-mono = mono j
  ; E-mul = mul j
  ; E-mul⁻ = mul⁻ j
  ; E-one = one j
  ; E-one⁻ = one⁻ j
  }
