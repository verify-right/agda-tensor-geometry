{-# OPTIONS --safe --without-K #-}
-- Slice bound for the partial-transpose decomposition of the identity tensor, over a field.
--
-- If wires m n = F + Γ E on Tensor (m ∷ n ∷ m ∷ n ∷ []) (`Tensor.PartialTranspose`) with cut factorizations
-- Factor r F and Factor r E, then fixing j = j′ = y gives the m × m identity as a sum of two matrices that
-- factor through r terms, and fixing i = i′ = x gives the n × n identity likewise.  Rank is subadditive
-- (`LinearAlgebra.RankSum.rank-add`) and rank of the identity is its size (`rank-identity`), so
--   slice-bound-X : Fin n → m ≤ r + r        slice-bound-Y : Fin m → n ≤ r + r
-- (m and n may differ; the slices exist when the other dimension is positive).
-- Equivalently, over a field, two-cut decompositions with ranks ≤ r need 2r ≥ max m n.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.PartialTransposeSlice {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
import Data.Nat.Base as N
open import Data.Nat.Base using (_≤_; _+_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-mono-≤)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through; rank-add; _+M_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld
open CommutativeRing Fld using (_*_; *-comm; *-identityʳ; 1#) renaming (_+_ to _⊞_)
open import Tensor.Finite S using (Tensor; I; sum-cong-≋)
open import Tensor.CutRank S using (Factor; left; right; equal)
open import Tensor.PartialTranspose S using (Γ; wires)

-- A matrix with a factorization through r terms has rank ≤ r.
rank-≤-factor : ∀ {p s r} (M : Matrix p s) (L : Matrix p r) (Rm : Matrix r s) →
  M ≈ (L ∙ Rm) → Solve.rank M ≤ r
rank-≤-factor M L Rm e = ≤-trans (≤-reflexive (rank-cong e)) (rank-through L Rm)

I-diag : ∀ {k} (y : Fin k) → I y y ≡ 1#
I-diag zero = refl
I-diag (suc y) = I-diag y

Id≡I : ∀ k (i j : Fin k) → Id k i j ≡ I i j
Id≡I (N.suc k) zero zero = refl
Id≡I (N.suc k) zero (suc j) = refl
Id≡I (N.suc k) (suc i) zero = refl
Id≡I (N.suc k) (suc i) (suc j) = Id≡I k i j

module _ {m n r : ℕ} {F E : Tensor (m ∷ n ∷ m ∷ n ∷ [])} (fF : Factor {m ∷ n ∷ []} {m ∷ n ∷ []} r F)
  (fE : Factor {m ∷ n ∷ []} {m ∷ n ∷ []} r E) (w : ∀ x → wires m n x ≡ F x ⊞ Γ E x) where

  -- Slice j = j′ = y: I_m = F_y + E_y.
  slice-bound-X : Fin n → m ≤ r + r
  slice-bound-X y = ≤-trans (≤-reflexive (sym (rank-identity m)))
    (≤-trans (≤-reflexive (rank-cong sum-eq)) (≤-trans (rank-add MF ME) (+-mono-≤ rF rE)))
    where
    MF ME : Matrix m m
    MF i i′ = F (i , y , i′ , y , tt)
    ME i i′ = E (i , y , i′ , y , tt)
    rF : Solve.rank MF ≤ r
    rF = rank-≤-factor MF (λ i k → left fF k (i , y , tt)) (λ k i′ → right fF k (i′ , y , tt))
           (λ i i′ → equal fF (i , y , i′ , y , tt))
    rE : Solve.rank ME ≤ r
    rE = rank-≤-factor ME (λ i k → left fE k (i , y , tt)) (λ k i′ → right fE k (i′ , y , tt))
           (λ i i′ → equal fE (i , y , i′ , y , tt))
    sum-eq : Id m ≈ (MF +M ME)
    sum-eq i i′ = trans (Id≡I m i i′)
      (trans (sym (trans (cong (I i i′ *_) (I-diag y)) (*-identityʳ _)))
        (w (i , y , i′ , y , tt)))

  -- Slice i = i′ = x: I_n = F_x + Eᵀ_x, the second summand factored through r terms with sides exchanged.
  slice-bound-Y : Fin m → n ≤ r + r
  slice-bound-Y x = ≤-trans (≤-reflexive (sym (rank-identity n)))
    (≤-trans (≤-reflexive (rank-cong sum-eq)) (≤-trans (rank-add MF ME) (+-mono-≤ rF rE)))
    where
    MF ME : Matrix n n
    MF j j′ = F (x , j , x , j′ , tt)
    ME j j′ = E (x , j′ , x , j , tt)
    rF : Solve.rank MF ≤ r
    rF = rank-≤-factor MF (λ j k → left fF k (x , j , tt)) (λ k j′ → right fF k (x , j′ , tt))
           (λ j j′ → equal fF (x , j , x , j′ , tt))
    rE : Solve.rank ME ≤ r
    rE = rank-≤-factor ME (λ j k → right fE k (x , j , tt)) (λ k j′ → left fE k (x , j′ , tt))
           (λ j j′ → trans (equal fE (x , j′ , x , j , tt)) (sum-cong-≋ {r} (λ k → *-comm (left fE k (x , j′ , tt)) (right fE k (x , j , tt)))))
    sum-eq : Id n ≈ (MF +M ME)
    sum-eq j j′ = trans (Id≡I n j j′)
      (trans (sym (trans (cong (_* I j j′) (I-diag x)) (CommutativeRing.*-identityˡ Fld _)))
        (w (x , j , x , j′ , tt)))
