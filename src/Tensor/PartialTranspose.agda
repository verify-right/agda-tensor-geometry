{-# OPTIONS --safe --without-K #-}
-- Partial transpose and the two-cut decomposition, over any commutative semiring.
--
-- A tensor of shape m ∷ n ∷ m′ ∷ n has coefficients T (i , j , i′ , j′ , tt).  Its first cut has rows (i,j)
-- and columns (i′,j′); `Γ T (i,j,i′,j′) = T (i,j′,i′,j)` exchanges j and j′, so the first cut of `Γ T` is the
-- second cut of T, with rows (i,j′) and columns (i′,j).
--
--   Γ : ∀ {m n m′} → Tensor (m ∷ n ∷ m′ ∷ n ∷ []) → Tensor (m ∷ n ∷ m′ ∷ n ∷ [])
--   Γ-involutive : Γ (Γ T) ≈ᵗ T
--   Γ-wires      : Γ (wires m n) ≈ᵗ wires m n        -- wires m n (i,j,i′,j′) = I i i′ * I j j′
--   two-cut⇒partial-transpose, partial-transpose⇒two-cut :
--     (T = A + B, Factor r A, Factor r (Γ B))   ⇔   (T = F + Γ E, Factor r F, Factor r E)
--   identity-two-cut⇔partial-transpose : the case T = wires m n, where Γ T = T.
--
-- `Factor r S` (Tensor.CutRank) is a factorization of the first cut through r terms; over a field it is
-- equivalent to rank ≤ r of the flattening (`Tensor.CutFlatten.rank-flatten-≤`, `factor-flatten`).
-- The correspondence is E = Γ B, F = A.  Factors m and n may differ.
-- Related: `Arithmetic.CrossingFlatten.Works` states the case T = wires for channel assemblies.
-- Slice bound 2r ≥ max m n: `Tensor.PartialTransposeSlice`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PartialTranspose {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _+_; _*_; refl; sym; trans; +-cong)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; _∷_; [])
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; zero; suc)
open import Function.Bundles using (_⇔_; mk⇔)
open import Tensor.Finite R using (Tensor; _≈ᵗ_; I)
open import Tensor.CutRank R using (Factor; factor; left; right; equal)

Shape4 : ℕ → ℕ → ℕ → List ℕ
Shape4 m n m′ = m ∷ n ∷ m′ ∷ n ∷ []

Γ : ∀ {m n m′} → Tensor (Shape4 m n m′) → Tensor (Shape4 m n m′)
Γ T (i , j , i′ , j′ , tt) = T (i , j′ , i′ , j , tt)

Γ-involutive : ∀ {m n m′} (T : Tensor (Shape4 m n m′)) → Γ (Γ T) ≈ᵗ T
Γ-involutive T (i , j , i′ , j′ , tt) = refl

wires : ∀ m n → Tensor (Shape4 m n m)
wires m n (i , j , i′ , j′ , tt) = I i i′ * I j j′

I-sym : ∀ {k} (i j : Fin k) → I i j ≈ I j i
I-sym zero zero = refl
I-sym zero (suc j) = refl
I-sym (suc i) zero = refl
I-sym (suc i) (suc j) = I-sym i j

Γ-wires : ∀ m n → Γ (wires m n) ≈ᵗ wires m n
Γ-wires m n (i , j , i′ , j′ , tt) = CommutativeSemiring.*-cong R refl (I-sym j′ j)

module _ {m n m′ r : ℕ} {T : Tensor (Shape4 m n m′)} where

  two-cut⇒partial-transpose : ∀ {A B : Tensor (Shape4 m n m′)} → T ≈ᵗ (λ x → A x + B x) → Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r A →
    Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r (Γ B) →
    Σ (Tensor (Shape4 m n m′) × Tensor (Shape4 m n m′)) λ { (F , E) →
      T ≈ᵗ (λ x → F x + Γ E x) × Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r F × Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r E }
  two-cut⇒partial-transpose {A} {B} e fa fb =
    (A , Γ B) , (λ x → trans (e x) (+-cong refl (sym (Γ-involutive B x)))) , fa , fb

  partial-transpose⇒two-cut : ∀ {F E : Tensor (Shape4 m n m′)} → T ≈ᵗ (λ x → F x + Γ E x) → Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r F →
    Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r E →
    Σ (Tensor (Shape4 m n m′) × Tensor (Shape4 m n m′)) λ { (A , B) →
      T ≈ᵗ (λ x → A x + B x) × Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r A × Factor {m ∷ n ∷ []} {m′ ∷ n ∷ []} r (Γ B) }
  partial-transpose⇒two-cut {F} {E} e ff fe =
    (F , Γ E) , e , ff , factor (left fe) (right fe) (λ x → trans (sym (Γ-involutive E x)) (equal fe x))
