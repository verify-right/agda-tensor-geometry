{-# OPTIONS --safe --without-K #-}
-- The coefficient differential on flat coefficient matrices, A-side term.
--
-- With T(A, A′) = Coord(A) · K(A′) (νA × νA′) the first term of `ProductChainDifferential.coefficient-differential-sum`,
--   Σ_{A′} D(A, A′) Θ_{(A,B)←(A′,B)} c(A′, B),
-- is (dA · flatten c) at the flat indices of (A, i) and (B, j), where dA is the a × a matrix with blocks D(A, A′) T(A, A′)
-- (`A-term`). The factor Ũ_{B,B} of `Θ-factor` is the identity because Coord · K = I (`KernelBasis.coordinates-of-generators`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.FlatDifferential {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Product.Base using (_,_; proj₁; proj₂; Σ)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (replicate)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans; sym)
open import Finite.SubsetBlocks using (Subset; total; inject; locate; locate-inject)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; dot)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (Coord; K; coordinates-of-generators)
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU)
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (Coef; Θ; Θ-factor)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.DeletionMatrix Field using (D; sumV; sumV-cong)
import Finite.SubsetBlocksSum Field as SB
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_*_)

-- Change of basis between the kernel bases at A and A′.
T : ∀ (A A′ : Subset m) → Fin (νA A) → Fin (νA A′) → Fin q
T A A′ = Coord (stackU Rs A) ∙ K (stackU Rs A′)

block : Σ (Subset m) (λ A → Fin (νA A)) → Σ (Subset m) (λ A → Fin (νA A)) → Fin q
block (A , k) (A′ , l) = D A A′ * T A A′ k l

dA : Fin a → Fin a → Fin q
dA i j = block (locate νA i) (locate νA j)

dA-inject : ∀ A A′ k l → dA (inject νA A k) (inject νA A′ l) ≡ D A A′ * T A A′ k l
dA-inject A A′ k l = cong₂ block (locate-inject νA A k) (locate-inject νA A′ l)

open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-transpose; ∙-congʳ; Id-right; Id-sym)
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using ()

-- Θ at (A,B) ← (A′,B) is the left factor alone: the right factor Kᵀ · Coordᵀ is the identity.
Θ-same-B : ∀ (A A′ : Subset m) (B : Subset m′) (c′ : Coef A′ B) → Θ A B A′ B c′ ≈ (T A A′ ∙ c′)
Θ-same-B A A′ B c′ = ≈-trans (Θ-factor A B A′ B c′) (≈-trans (∙-congʳ (T A A′ ∙ c′) Ũ≈I) (Id-right (T A A′ ∙ c′)))
  where
  Ũ≈I : ((K ((stackU Ss B ᵀ) ᵀ) ᵀ) ∙ (Coord ((stackU Ss B ᵀ) ᵀ) ᵀ)) ≈ Id _
  Ũ≈I = ≈-trans (≈-sym (∙-transpose (Coord ((stackU Ss B ᵀ) ᵀ)) (K ((stackU Ss B ᵀ) ᵀ))))
          (≈-trans (λ i j → coordinates-of-generators ((stackU Ss B ᵀ) ᵀ) j i) (Id-sym _))

open import Matrix.Base (CommutativeRing.semiring Field) using (sum; sum-cong-≋; *-distribˡ-sum)
open CommutativeRing Field using (*-assoc)

-- The A-side term of the coefficient differential is the flat matrix dA applied to the flat coefficients.
A-term : ∀ (c : ∀ A B → Coef A B) (A : Subset m) (B : Subset m′) i j →
  sumV (λ A′ → D A A′ * Θ A B A′ B (c A′ B) i j) ≡ sum {a} (λ l → dA (inject νA A i) l * flatten c l (inject μB B j))
A-term c A B i j = sym (trans (SB.sum-blocks νA (λ l → dA (inject νA A i) l * flatten c l (inject μB B j)))
  (sumV-cong blk))
  where
  blk : ∀ A′ → sum {νA A′} (λ l → dA (inject νA A i) (inject νA A′ l) * flatten c (inject νA A′ l) (inject μB B j))
                  ≡ D A A′ * Θ A B A′ B (c A′ B) i j
  blk A′ = trans (sum-cong-≋ {νA A′} (λ l → cong₂ _*_ (dA-inject A A′ i l) (unflatten-flatten c A′ B l j)))
    (trans (sum-cong-≋ {νA A′} (λ l → *-assoc (D A A′) (T A A′ i l) (c A′ B l j)))
      (trans (sym (*-distribˡ-sum {νA A′} (D A A′) (λ l → T A A′ i l * c A′ B l j)))
        (cong (D A A′ *_) (sym (Θ-same-B A A′ B (c A′ B) i j)))))

------------------------------------------------------------------------
-- The B side.

-- Change of basis between the kernel bases at B′ and B (μB′ × μB).
U : ∀ (B B′ : Subset m′) → Fin (μB B′) → Fin (μB B) → Fin q
U B B′ = (K ((stackU Ss B′ ᵀ) ᵀ) ᵀ) ∙ (Coord ((stackU Ss B ᵀ) ᵀ) ᵀ)

-- Rows indexed by B′, columns by B: the transpose of the B-side differential matrix.
blockB : Σ (Subset m′) (λ B → Fin (μB B)) → Σ (Subset m′) (λ B → Fin (μB B)) → Fin q
blockB (B′ , k) (B , l) = D B B′ * U B B′ k l

dBT : Fin b → Fin b → Fin q
dBT i j = blockB (locate μB i) (locate μB j)

dBT-inject : ∀ B B′ k l → dBT (inject μB B′ k) (inject μB B l) ≡ D B B′ * U B B′ k l
dBT-inject B B′ k l = cong₂ blockB (locate-inject μB B′ k) (locate-inject μB B l)

open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-congˡ; Id-left)

-- Θ at (A,B) ← (A,B′) is the right factor alone.
Θ-same-A : ∀ (A : Subset m) (B B′ : Subset m′) (c′ : Coef A B′) → Θ A B A B′ c′ ≈ (c′ ∙ U B B′)
Θ-same-A A B B′ c′ = ≈-trans (Θ-factor A B A B′ c′)
  (∙-congˡ (U B B′) (≈-trans (∙-congˡ c′ (λ i k → coordinates-of-generators (stackU Rs A) i k)) (Id-left c′)))

import Presentation.SignDiagonal Field as SD
open import Presentation.ProductSubsets Field using (σ)
open CommutativeRing Field using (*-comm; 0#)
import Finite.SubsetBlocks as FSB

-- The σ-weighted B-side term: σ(A,A) times the flat coefficients row of (A, i) times dBT.
B-term : ∀ (c : ∀ A B → Coef A B) (A : Subset m) (B : Subset m′) i j →
  sumV (λ A′ → σ A A′ * sumV (λ B′ → D B B′ * Θ A B A′ B′ (c A′ B′) i j))
  ≡ σ A A * sum {b} (λ l → flatten c (inject νA A i) l * dBT l (inject μB B j))
B-term c A B i j = trans (SD.sumV-pick _ A off)
  (cong (σ A A *_) (sym (trans (SB.sum-blocks μB (λ l → flatten c (inject νA A i) l * dBT l (inject μB B j)))
    (sumV-cong blk))))
  where
  off : ∀ A′ → A′ ≢ A → σ A A′ * sumV (λ B′ → D B B′ * Θ A B A′ B′ (c A′ B′) i j) ≡ 0#
  off A′ ne = trans (cong (λ x → x * sumV (λ B′ → D B B′ * Θ A B A′ B′ (c A′ B′) i j)) (SD.σ-off A A′ (λ e → ne (sym e)))) (CommutativeRing.zeroˡ Field _)
  blk : ∀ B′ → sum {μB B′} (λ l → flatten c (inject νA A i) (inject μB B′ l) * dBT (inject μB B′ l) (inject μB B j))
                ≡ D B B′ * Θ A B A B′ (c A B′) i j
  blk B′ = trans (sum-cong-≋ {μB B′} (λ l → cong₂ _*_ (unflatten-flatten c A B′ i l) (dBT-inject B B′ l j)))
    (trans (sum-cong-≋ {μB B′} (λ l → trans (sym (*-assoc (c A B′ i l) (D B B′) (U B B′ l j)))
              (trans (cong (_* U B B′ l j) (*-comm (c A B′ i l) (D B B′))) (*-assoc (D B B′) (c A B′ i l) (U B B′ l j)))))
      (trans (sym (*-distribˡ-sum {μB B′} (D B B′) (λ l → c A B′ i l * U B B′ l j)))
        (cong (D B B′ *_) (sym (Θ-same-A A B B′ (c A B′) i j)))))

open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (coefficient-differential; coefficient-differential-sum)

-- The coefficient differential in flat form:  d̂c = dA · c + σ_A c dB  (rows: σ(A,A) is the sign of the row block).
flat-differential : ∀ (c : ∀ A B → Coef A B) (A : Subset m) (B : Subset m′) i j →
  coefficient-differential c A B i j ≡
    CommutativeRing._+_ Field (sum {a} (λ l → dA (inject νA A i) l * flatten c l (inject μB B j)))
      (σ A A * sum {b} (λ l → flatten c (inject νA A i) l * dBT l (inject μB B j)))
flat-differential c A B i j = trans (coefficient-differential-sum c A B i j)
  (cong₂ (CommutativeRing._+_ Field) (A-term c A B i j) (B-term c A B i j))
