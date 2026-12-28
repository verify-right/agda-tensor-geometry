{-# OPTIONS --safe --without-K #-}
-- Base case k = 2 of the cut extraction: for T on a ∷ b ∷ [] and the cut [a] | [b], the pivot count of T is the cut rank
-- and T restricts to the EPR pair of that size between the two legs (`Arithmetic.PairwiseBase.base2`, `Tensor.EPRPairMask.pair⇒mask`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionBase {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; *-identityʳ; +-identityʳ)
open import Data.Fin.Base using (remQuot)
open import Tensor.IndexFin using (size)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥-elim)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.EPRPairMask S using (pair⇒mask)
open import Tensor.MaskShape
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.PrefixCutRank isField inverse nontrivial using (rankCut-pm′)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankReindex isField inverse nontrivial using (rank-reindex-≤)
open import Arithmetic.PairwiseBase Field _≟_ (λ {x} nz → inverse x nz) using (base2; pivotCount)
open import Arithmetic.CutExtraction isField inverse nontrivial using (Thm; cross)

open import Arithmetic.PairwiseBaseRank isField inverse nontrivial using (pivotCount-rank)
open import Arithmetic.PairwiseBase Field _≟_ (λ {x} nz → inverse x nz) using (lift3)
open import Arithmetic.GreedyRankBridge isField inverse nontrivial using (flat)
open import Arithmetic.GreedyRankBlocks isField inverse nontrivial using (regroup; rank-flatten-regroup)

-- Column j of the regrouped tensor is column proj₁ (remQuot j) of lift3 T (the size of [a] is a * 1).
colIx : ∀ a → Fin (size (a ∷ [])) → Fin a
colIx a j = proj₁ (remQuot {a} 1 j)

rank-base≤ : ∀ a b (T : Tensor (a ∷ b ∷ [])) → rankCut (pm (a ∷ []) (b ∷ [])) T ≤ pivotCount T
rank-base≤ a b T = ≤-trans (≤-reflexive (trans (rankCut-pm′ (a ∷ []) (b ∷ []) T) (rank-flatten-regroup {a ∷ []} {[]} {b} T)))
  (≤-trans (≤-reflexive (rank-cong {X = flat (regroup {a ∷ []} {[]} {b} T)} {Y = λ i j → flat (lift3 T) i (colIx a j)} (λ i j → refl)))
    (≤-trans (rank-reindex-≤ (λ i → i) (colIx a) (flat (lift3 T))) (≤-reflexive (pivotCount-rank T))))

-- Theorem 3.2 for k = 2: the pivot count is the exponent of the single crossing pair.
base-thm : ∀ a b (T : Tensor (a ∷ b ∷ [])) → Thm (a ∷ b ∷ []) (pm (a ∷ []) (b ∷ [])) T
base-thm a b T R sc 1≤ ≤R = (λ _ _ → pivotCount T) , wit , bound
  where
  m = pivotCount T
  e : Restricts T (EprM {a ∷ b ∷ []} (pairF (a ∷ b ∷ []) zero (suc zero)) m)
  e = pair⇒mask {T = T} (a ∷ b ∷ []) 0 1 m (s≤s z≤n) (s≤s (s≤s z≤n)) (base2 T)
  wit : ∀ i j → maskAt (a ∷ b ∷ []) (pm (a ∷ []) (b ∷ [])) i ≡ true → maskAt (a ∷ b ∷ []) (pm (a ∷ []) (b ∷ [])) j ≡ false →
    Restricts T (EprM {a ∷ b ∷ []} (pairF (a ∷ b ∷ []) i j) m)
  wit zero zero mi ()
  wit zero (suc zero) mi mj = e
  wit (suc zero) j () mj
  bound : rankCut (pm (a ∷ []) (b ∷ [])) T ≤ ∏ (λ i → ∏ (λ j → cross {a ∷ b ∷ []} (pm (a ∷ []) (b ∷ [])) (λ _ _ → m) i j))
  bound = ≤-trans (rank-base≤ a b T) (≤-reflexive (sym (trans (*-identityʳ (m ℕ.* 1 ℕ.+ 0)) (trans (+-identityʳ (m ℕ.* 1)) (*-identityʳ m)))))
