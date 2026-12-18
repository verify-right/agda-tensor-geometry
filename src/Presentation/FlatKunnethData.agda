{-# OPTIONS --safe --without-K #-}
-- The data of `Algebra.FieldKunneth` for the flat coefficient differentials: square-zero additive maps, linear, and
-- homogeneous of degree +1 for the gradings −|A| and −|B|.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.FlatKunnethData {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Finite.SubsetBlocks using (locate)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.FlatDifferential isField inverse nontrivial Rs Ss using (dA; dBT; T; U; block; blockB)
open import Presentation.FlatSquareZero isField inverse nontrivial Rs Ss using (dA-square)
open import Presentation.FlatSquareZeroB isField inverse nontrivial Rs Ss using (dBT-square)
open import Presentation.DegreeOfD Field using (D-size)
open import Presentation.DeletionMatrix Field using (D)
open import Presentation.ProductSubsets Field using (size)
open import Algebra.GradedBySize Field using (deg; homog-by-size)
open import Algebra.Graded Field using (Homog)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_)
open import Algebra.MatrixContraction Field using (act; act-·; act-cong; act-0)
open import Algebra.LinearMap Field using (Linear; act-linear)
open import Matrix.Base (CommutativeRing.semiring Field) using (Matrix; sum; sum-cong-≋; _·_)
open CommutativeRing Field using (_*_; 0#; zeroˡ; _≈_; *-comm)
open import Data.Nat.Base using (suc)

szA : Fin a → ℕ
szA i = size (proj₁ (locate νA i))

szB : Fin b → ℕ
szB j = size (proj₁ (locate μB j))

-- B-side matrix: dB i j = dBT j i.
dB : Fin b → Fin b → Fin q
dB i j = dBT j i

block-zero : ∀ pa pb → D (proj₁ pa) (proj₁ pb) ≈ 0# → block pa pb ≈ 0#
block-zero (A , k) (A′ , l) z = trans (cong (λ y → y * T A A′ k l) z) (zeroˡ _)

blockB-zero : ∀ pb pa → D (proj₁ pa) (proj₁ pb) ≈ 0# → blockB pb pa ≈ 0#
blockB-zero (B′ , k) (B , l) z = trans (cong (λ y → y * U B B′ k l) z) (zeroˡ _)

dA-vanish : ∀ i j → szA j ≢ suc (szA i) → dA i j ≈ 0#
dA-vanish i j ne = block-zero (locate νA i) (locate νA j) (D-size (proj₁ (locate νA i)) (proj₁ (locate νA j)) ne)

dB-vanish : ∀ i j → szB j ≢ suc (szB i) → dB i j ≈ 0#
dB-vanish i j ne = blockB-zero (locate μB j) (locate μB i) (D-size (proj₁ (locate μB i)) (proj₁ (locate μB j)) ne)

-- Gradings −|A| and −|B| on the flat indices.
δA : _
δA = deg szA
δB : _
δB = deg szB

hA : Homog δA δA _ (act dA)
hA = homog-by-size szA dA dA-vanish
hB : Homog δB δB _ (act dB)
hB = homog-by-size szB dB dB-vanish

-- Square zero as maps.
ddA : ∀ x i → (act dA ⟨$⟩ (act dA ⟨$⟩ x)) i ≈ 0#
ddA x i = trans (act-· dA dA x i) (trans (act-cong {A = dA · dA} {B = λ _ _ → 0#} dA-square x i) (act-0 x i))

dB-square : ∀ i j → sum {b} (λ x → dB i x * dB x j) ≡ 0#
dB-square i j = trans (sum-cong-≋ {b} (λ x → *-comm (dB i x) (dB x j))) (dBT-square j i)

ddB : ∀ x i → (act dB ⟨$⟩ (act dB ⟨$⟩ x)) i ≈ 0#
ddB x i = trans (act-· dB dB x i) (trans (act-cong {A = dB · dB} {B = λ _ _ → 0#} dB-square x i) (act-0 x i))

linA : Linear (act dA)
linA = act-linear dA
linB : Linear (act dB)
linB = act-linear dB
