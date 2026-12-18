{-# OPTIONS --safe --without-K #-}
-- The flat B-side differential squares to zero: dBT · dBT = 0. Same argument as `FlatSquareZero`, transposed:
-- U(B,B′) = Coord(B′)ᵀ… = T(B,B′)ᵀ, where T(B,B′) = Coord(B)·K(B′), so the block of (dBT)² at (B₁, B₃) is
-- (Σ_{B₂} D(B₃,B₂) D(B₂,B₁)) T(B₃,B₁)ᵀ = 0.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.FlatSquareZeroB {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base
import Data.Bool.Base
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans; sym)
open import Finite.SubsetBlocks using (Subset; inject; locate; inject-locate)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (Coord; K)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-transpose; ≈-sym)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.FlatDifferential isField inverse nontrivial Rs Ss using (U; dBT; dBT-inject)
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU)
open import Presentation.KernelSubset isField inverse nontrivial Ss using (T-compose)
open import Presentation.DeletionMatrix Field using (D; DD; sumV; sumV-cong)
import Finite.SubsetBlocksSum Field as SB
import Presentation.SignDiagonal Field as SD
import Polynomial.IntegerSolver Field as S
open S using (_:+_; _:*_; :-_; _:=_)
open import Matrix.Base (CommutativeRing.semiring Field) using (sum; sum-cong-≋; sum-zero; *-distribˡ-sum)
open CommutativeRing Field using (_*_; _+_; 0#; zeroˡ; zeroʳ)

-- T on the B side.
TB : ∀ (B B′ : Subset m′) → Fin (μB B) → Fin (μB B′) → Fin q
TB B B′ = Coord (stackU Ss B) ∙ K (stackU Ss B′)

U-transpose : ∀ B B′ (k : Fin (μB B′)) (l : Fin (μB B)) → U B B′ k l ≡ TB B B′ l k
U-transpose B B′ k l = ≈-sym (∙-transpose (Coord ((stackU Ss B ᵀ) ᵀ)) (K ((stackU Ss B′ ᵀ) ᵀ))) k l

-- Block (B₁, B₃) of (dBT)²: the middle block B₂ contributes (D(B₃,B₂) D(B₂,B₁)) T(B₃,B₁)ᵀ.
block-square : ∀ (B₁ B₃ B₂ : Subset m′) (k : Fin (μB B₁)) (l : Fin (μB B₃)) →
  sum {μB B₂} (λ x → dBT (inject μB B₁ k) (inject μB B₂ x) * dBT (inject μB B₂ x) (inject μB B₃ l))
  ≡ (D B₃ B₂ * D B₂ B₁) * TB B₃ B₁ l k
block-square B₁ B₃ B₂ k l = trans (sum-cong-≋ {μB B₂} (λ x → cong₂ _*_ (dBT-inject B₂ B₁ k x) (dBT-inject B₃ B₂ x l))) (by (SD.D-zero-or-sub B₂ B₁))
  where
  by : D B₂ B₁ ≡ 0# ⊎ (∀ i → Data.Vec.Base.lookup B₂ i ≡ Data.Bool.Base.true → Data.Vec.Base.lookup B₁ i ≡ Data.Bool.Base.true) →
    sum {μB B₂} (λ x → (D B₂ B₁ * U B₂ B₁ k x) * (D B₃ B₂ * U B₃ B₂ x l)) ≡ (D B₃ B₂ * D B₂ B₁) * TB B₃ B₁ l k
  by (inj₁ z) = trans (sum-cong-≋ {μB B₂} (λ x → trans (cong (λ y → (y * U B₂ B₁ k x) * (D B₃ B₂ * U B₃ B₂ x l)) z)
      (trans (cong (λ y → y * (D B₃ B₂ * U B₃ B₂ x l)) (zeroˡ _)) (zeroˡ _))))
    (trans (sum-zero (μB B₂)) (sym (trans (cong (λ y → (D B₃ B₂ * y) * TB B₃ B₁ l k) z) (trans (cong (λ y → y * TB B₃ B₁ l k) (zeroʳ _)) (zeroˡ _)))))
  by (inj₂ sub) = trans (sum-cong-≋ {μB B₂} (λ x →
        trans (cong₂ (λ u v → (D B₂ B₁ * u) * (D B₃ B₂ * v)) (U-transpose B₂ B₁ k x) (U-transpose B₃ B₂ x l))
          (S.solve 4 (λ X t Y u → (X :* t) :* (Y :* u) := (Y :* X) :* (u :* t)) refl
            (D B₂ B₁) (TB B₂ B₁ x k) (D B₃ B₂) (TB B₃ B₂ l x))))
    (trans (sym (*-distribˡ-sum {μB B₂} (D B₃ B₂ * D B₂ B₁) (λ x → TB B₃ B₂ l x * TB B₂ B₁ x k)))
      (cong ((D B₃ B₂ * D B₂ B₁) *_) (T-compose B₃ {B₂} {B₁} sub l k)))

dBT-square-inject : ∀ (B₁ B₃ : Subset m′) (k : Fin (μB B₁)) (l : Fin (μB B₃)) →
  sum {b} (λ x → dBT (inject μB B₁ k) x * dBT x (inject μB B₃ l)) ≡ 0#
dBT-square-inject B₁ B₃ k l = trans (SB.sum-blocks μB (λ x → dBT (inject μB B₁ k) x * dBT x (inject μB B₃ l)))
  (trans (sumV-cong (λ B₂ → block-square B₁ B₃ B₂ k l))
    (trans (SD.sumV-scaleʳ (λ B₂ → D B₃ B₂ * D B₂ B₁) (TB B₃ B₁ l k))
      (trans (cong (λ y → y * TB B₃ B₁ l k) (DD B₃ B₁)) (zeroˡ _))))

dBT-square : ∀ (i j : Fin b) → sum {b} (λ x → dBT i x * dBT x j) ≡ 0#
dBT-square i j = trans (cong₂ (λ u v → sum {b} (λ x → dBT u x * dBT x v)) (sym (inject-locate μB i)) (sym (inject-locate μB j)))
  (dBT-square-inject (proj₁ (locate μB i)) (proj₁ (locate μB j)) (proj₂ (locate μB i)) (proj₂ (locate μB j)))
