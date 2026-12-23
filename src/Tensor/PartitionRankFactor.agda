{-# OPTIONS --safe --without-K #-}
-- Rank factorization gives a partition-rank certificate (d = 1, matrices).
--
-- A matrix M : w × n over F_q is a tensor on the legs (w ∷ n ∷ []). If M = C·E with C : w × k and
-- E : k × n, then M = Σ_{l<k} C(−,l) ⊗ E(l,−) is a sum of k product terms with S = {first leg}
-- (`PR-factor : PR k`). With the rank factorization k = rank M of `LinearAlgebra.RankTranspose.Split`
-- this gives `PR-rank : PR (rank M) M`, which is the true partition rank of a matrix; `PR-rows` gives
-- only the bound by the number of rows.
-- Reference: Naslund, "The partition rank of a tensor and k-right corners in F_q^n",
-- doi:10.1016/j.jcta.2020.105190, Definition 1.1 (for two legs, partition rank = matrix rank).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.PartitionRankFactor {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Tensor.AnalyticBias isField using (R)
open import Tensor.Finite R using (Tensor)
open import Tensor.PartitionRank R
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (module Split)

-- A matrix as a tensor on two legs.
asTensor : ∀ {w n} → Matrix w n → Tensor (w ∷ n ∷ [])
asTensor M (o , j , tt) = M o j

-- A product of k column-times-row terms is a certificate of length k.
PR-factor : ∀ {w n} k (C : Matrix w k) (E : Matrix k n) → PR k (asTensor (C ∙ E))
PR-factor zero    C E = nil (λ _ → refl)
PR-factor (suc k) C E = cons term (PR-factor k (λ o l → C o (fs l)) (λ l j → E (fs l) j)) (λ _ → refl)
  where
  term : Term _
  term = record { mask = true , false , tt ; nonempty = tt ; a = λ { (o , tt) → C o fz } ; b = λ { (j , tt) → E fz j } }

-- Certificates transfer along equality of matrices.
PR-matrix≡ : ∀ {w n k} {M M′ : Matrix w n} → (∀ o j → M o j ≡ M′ o j) → PR k (asTensor M) → PR k (asTensor M′)
PR-matrix≡ e p = PR-cong p (λ { (o , j , tt) → e o j })

-- The partition rank of a matrix is at most its rank.
PR-rank : ∀ {w n} (M : Matrix w n) → PR (Solve.rank M) (asTensor M)
PR-rank {w} {n} M = subst-len {T = asTensor M} (sym (Split.rank-pivots M))
  (PR-matrix≡ {w} {n} {M = Split.C M ∙ Split.E M} {M} (λ o j → sym (Split.A≡CE M o j)) (PR-factor (Split.k M) (Split.C M) (Split.E M)))
  where
  subst-len : ∀ {w n k k′} {T : Tensor (w ∷ n ∷ [])} → k ≡ k′ → PR k T → PR k′ T
  subst-len refl p = p
