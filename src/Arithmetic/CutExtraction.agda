{-# OPTIONS --safe --without-K #-}
-- The statement of the cut extraction (Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2, witness form) for an arbitrary shape and cut,
-- and the transport of the statement along equalities of shape and cut.
--
-- Statement. For T on fs and a cut N, `Thm fs N T` says: given R + 1 distinct scalars and 1 ≤ rankCut N T ≤ R, there is a family
-- q of naturals on pairs of legs and, for every crossing pair (i marked by N, j not marked), a restriction witness
-- `Restricts T (EprM (pairF fs i j) (q i j))`, with  rankCut N T ≤ ∏_i ∏_j cross N q i j,  the product over crossing pairs.
-- Legs are positions `Fin |fs|`; masks of pairs are `Tensor.EPRPairF.pairF`.  Nothing depends on a decomposition fs = ds ++ rs.
--
-- The induction hypothesis is used at tensors whose shape and cut equal a prefix cut `pm ds rs` only propositionally
-- (`σ-kept`: the contraction of the last leg).  `cast-thm` transports the statement along such an equality of pairs (fs, N),
-- by matching the equality, so no shape equality is applied to indices.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtraction {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.Index using (Shape)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm; Uk; Nk)

-- The factor of a pair of legs: q i j for a crossing pair, 1 otherwise.
cross : ∀ {fs} → Mask fs → (Fin (length fs) → Fin (length fs) → ℕ) → Fin (length fs) → Fin (length fs) → ℕ
cross {fs} N Q i j = if maskAt fs N i ∧ not (maskAt fs N j) then Q i j else 1

Thm : ∀ fs (N : Mask fs) → Tensor fs → Set
Thm fs N T = ∀ (R : ℕ) → Scalars 0 R → 1 ≤ rankCut N T → rankCut N T ≤ R →
  Σ (Fin (length fs) → Fin (length fs) → ℕ) λ Q →
    (∀ i j → maskAt fs N i ≡ true → maskAt fs N j ≡ false → Restricts T (EprM (pairF fs i j) (Q i j)))
    × (rankCut N T ≤ ∏ (λ i → ∏ (λ j → cross N Q i j)))

------------------------------------------------------------------------
-- Transport along an equality of shape and cut

Pair : Set
Pair = Σ Shape Mask

cast-thm : ∀ {fs gs} {N : Mask fs} {M : Mask gs} (σ : _≡_ {A = Pair} (fs , N) (gs , M)) (T : Tensor fs) →
  Thm gs M (subst (λ p → Tensor (proj₁ p)) σ T) → Thm fs N T
cast-thm refl T h = h

-- The contraction of the last leg has the shape and cut of the prefix cut ds | ls.
σ-kept : ∀ ds ls b → _≡_ {A = Pair} (Unsel (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b) , Nk ds ls b) (ds ++ ls , pm ds ls)
σ-kept []       []       b = refl
σ-kept []       (l ∷ ls) b = cong (λ (p : Pair) → l ∷ proj₁ p , false , proj₂ p) (σ-kept [] ls b)
σ-kept (d ∷ ds) ls       b = cong (λ (p : Pair) → d ∷ proj₁ p , true , proj₂ p) (σ-kept ds ls b)
