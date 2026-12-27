{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.CutExtractionGeneralCor.cor-3-3-general` with the exponent written as |I|·|Iᶜ| = length (Sel fs N) · length (Unsel fs N).
--
-- The exponent of `cor-3-3-general` counts the marked and unmarked positions of the Boolean function `maskAt fs N`
-- (`Arithmetic.CrossingMaxFactor.cnt`).  `cnt-sel` and `cnt-unsel` identify these counts with the lengths of the two sides of the cut
-- (`Tensor.MaskShape.Sel`, `Unsel`), by induction on the leg list.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionGeneralLength {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _*_; _^_)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (not; true; false)
open import Data.List.Base using (length; _∷_; [])
open import Data.Product.Base using (Σ; _×_; _,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape using (Sel; Unsel; maskAt)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Arithmetic.PairwiseFill Field _≟_ (λ {x} nz → inverse x nz) using (Scalars)
open import Arithmetic.CrossingMaxFactor using (cnt)
open import Arithmetic.CutExtractionGeneral isField inverse nontrivial using (Ne)
open import Arithmetic.CutExtractionGeneralCor isField inverse nontrivial using (cor-3-3-general)

cnt-sel : ∀ fs (N : Mask fs) → cnt (maskAt fs N) ≡ length (Sel fs N)
cnt-sel []       _           = refl
cnt-sel (d ∷ fs) (true  , N) = cong ℕ.suc (cnt-sel fs N)
cnt-sel (d ∷ fs) (false , N) = cnt-sel fs N

cnt-unsel : ∀ fs (N : Mask fs) → cnt (not ∘ maskAt fs N) ≡ length (Unsel fs N)
cnt-unsel []       _           = refl
cnt-unsel (d ∷ fs) (true  , N) = cnt-unsel fs N
cnt-unsel (d ∷ fs) (false , N) = cong ℕ.suc (cnt-unsel fs N)

-- Corollary 3.3 for an arbitrary cut with legs on both sides, exponent |I|·|Iᶜ|.
cor-3-3-general-length : ∀ fs (N : Mask fs) → Ne (Sel fs N) → Ne (Unsel fs N) → (T : Tensor fs) → Scalars 0 (rankCut N T) →
  Σ (Fin (length fs)) λ i → Σ (Fin (length fs)) λ j → Σ ℕ λ m →
    maskAt fs N i ≡ true × maskAt fs N j ≡ false × Restricts T (EprM (pairF fs i j) m)
    × rankCut N T ≤ m ^ (length (Sel fs N) * length (Unsel fs N))
cor-3-3-general-length fs N ne₁ ne₂ T sc with cor-3-3-general fs N ne₁ ne₂ T sc
... | i , j , m , mi , mj , w , le =
  i , j , m , mi , mj , w , subst₂ (λ (a b : ℕ) → rankCut N T ≤ m ^ (a * b)) (cnt-sel fs N) (cnt-unsel fs N) le
