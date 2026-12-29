{-# OPTIONS --safe --without-K #-}
-- The action formula for the literal natCast tensor.
--
-- `natCast m` and the unit tensor ⟨m⟩ of shape (m, m, m) are restriction-equivalent
-- (`natT≃PT`). Their shapes agree by induction, but not definitionally: `natCast (suc m)`
-- is the direct sum `𝟙 ⊕ natCast m`, so a variable `m` does not reduce the shape.
-- Transport along that equality (`natT-shape`) identifies the index types. The transported
-- tensor has the same entries as ⟨m⟩ (`natT≈PT`), by `PT-suc-entry` and congruence of the
-- direct sum; the zero shape has no indices. Therefore matrices act by the same sum as on
-- ⟨m⟩ (`act-natT`, from `act-PT`). Restriction equivalence is not used: it does not identify
-- the index types and it is not an equality of entries.
-- Source: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988), §2,
-- https://doi.org/10.1515/crll.1988.384.102.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorStrassenAct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base as V using (Vec; toList; replicate)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality.Core as PE using (_≡_; refl; sym; cong; subst)
open import Tensor.Finite R using (Tensor; Matrix; Index; act; act-cong; _≈ᵗ_; ≋ᵐ-refl; sum; _∷_; [])
open import Arithmetic.TensorRestrictionSemiring R 3 using (tensor; shape)
open import Arithmetic.TensorDirectLaws R using (D; Sh+)
open import Arithmetic.LegZip using (zipV)
open import Tensor.Legwise using ()
open Tensor.Legwise.Ops R using (left; right)
open import Arithmetic.TensorKronLaws R using (𝟏)
open import Arithmetic.TensorStrassenNat R using (natT; PT; PT-suc-entry; act-PT)

-- `shape (natCast m) ≡ (m, m, m)`.
natT-shape : ∀ m → shape (natT m) PE.≡ (m V.∷ m V.∷ m V.∷ V.[])
natT-shape zero = PE.refl
natT-shape (suc m) = PE.cong (Sh+ (replicate 3 1)) (natT-shape m)

-- The source index `(i, j, k)` of shape `(m, m, m)`, read in the shape of `natCast m`.
natT-ix : ∀ {m} (i j k : Fin m) → Index (toList (shape (natT m)))
natT-ix {m} i j k = PE.subst Index (PE.sym (PE.cong toList (natT-shape m))) (i , j , k , tt)

private
  ones : Vec ℕ 3
  ones = replicate 3 1

  -- Direct sum commutes with transport of the right shape and the right tensor.
  subst-⊕ : ∀ {m} (w : Vec ℕ 3) (eq : w PE.≡ (m V.∷ m V.∷ m V.∷ V.[])) (T : Tensor (toList w)) →
    PE.subst (λ v → Tensor (toList v)) (PE.cong (Sh+ ones) eq) (D ones w (𝟏 3) T)
    ≈ᵗ D ones (m V.∷ m V.∷ m V.∷ V.[]) (𝟏 3) (PE.subst (λ v → Tensor (toList v)) eq T)
  subst-⊕ _ PE.refl T = λ _ → refl

  D-congʳ : ∀ {k} (v w : Vec ℕ k) (X : Tensor (toList v)) {Y Z : Tensor (toList w)} →
            Y ≈ᵗ Z → D v w X Y ≈ᵗ D v w X Z
  D-congʳ v w X {Y} {Z} Y≈Z j =
    +-cong (refl {x = act (left z) X j}) (act-cong (≋ᵐ-refl {As = right z}) Y≈Z j)
    where z = zipV _+ₙ_ v w

  apply-subst : ∀ {m} (w : Vec ℕ 3) (eq : w PE.≡ (m V.∷ m V.∷ m V.∷ V.[])) (T : Tensor (toList w))
                (i j k : Fin m) →
    PE.subst (λ v → Tensor (toList v)) eq T (i , j , k , tt)
    ≈ T (PE.subst Index (PE.sym (PE.cong toList eq)) (i , j , k , tt))
  apply-subst _ PE.refl T i j k = refl

-- `natCast m`, transported to shape `(m, m, m)`, has the same entries as ⟨m⟩.
natT≈PT : ∀ m → PE.subst (λ v → Tensor (toList v)) (natT-shape m) (tensor (natT m)) ≈ᵗ tensor (PT m)
natT≈PT zero (() , _)
natT≈PT (suc m) x =
  trans (subst-⊕ (shape (natT m)) (natT-shape m) (tensor (natT m)) x)
        (trans (D-congʳ ones (m V.∷ m V.∷ m V.∷ V.[]) (𝟏 3) (natT≈PT m) x)
               (PT-suc-entry m x))

-- The transported tensor at `(i, j, k)` is the original tensor at `natT-ix`.
natT-at : ∀ {m} (i j k : Fin m) →
  PE.subst (λ v → Tensor (toList v)) (natT-shape m) (tensor (natT m)) (i , j , k , tt)
  ≈ tensor (natT m) (natT-ix i j k)
natT-at {m} i j k = apply-subst (shape (natT m)) (natT-shape m) (tensor (natT m)) i j k

-- Action on `natCast m` after transport to shape `(m, m, m)`, at the output index `(i, j, k)`.
-- The output shape is `(n, n, n)` on the nose; the source shape is the one that is transported.
act-natT : ∀ {m n} (A B C : Matrix n m) (i j k : Fin n) →
  act (A ∷ (B ∷ (C ∷ [])))
      (PE.subst (λ v → Tensor (toList v)) (natT-shape m) (tensor (natT m)))
      (i , j , k , tt)
    ≈ sum {m} (λ s → A i s * (B j s * (C k s * 1#)))
act-natT {m} A B C i j k =
  trans (act-cong (≋ᵐ-refl {As = A ∷ (B ∷ (C ∷ []))}) (natT≈PT m) (i , j , k , tt))
        (act-PT A B C i j k)
