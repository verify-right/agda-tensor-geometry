{-# OPTIONS --safe --without-K #-}
-- Descent of a partition-rank certificate from 𝔽₄ to 𝔽₂.
--
-- 𝔽₄ = 𝔽₂(ω) with basis (1, ω) and λ(u + vω) = u. The constant vector (1,1) ∈ 𝔽₂² has the one-term
-- certificate over 𝔽₄: a ≡ ω, b = ω + 1 = ω⁻¹. `descendι` turns it into two 𝔽₂-terms
-- Σ_l a_l·b_l with a_l = coord_l(ω) = (0,1) and b_l = λ(β_l (ω+1)) = (1,1): 0·1 + 1·1 = 1.
module Tensor.PartitionRankExtensionExample where

open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
import Freyd.F2 as F2
open F2 using (o; i)
open import Algebra.F4 using (K; k0; k1; kω; kω+1; _+₄_; _*₄_; -₄_; isField₄)
open import LinearAlgebra.ArtinSchreierF4 using (embed; coord; basis)

ringF ringE : CommutativeRing 0ℓ 0ℓ
ringF = record { Carrier = F2.F ; _≈_ = _≡_ ; _+_ = F2._⊕_ ; _*_ = F2._⊗_ ; -_ = F2.⊖_ ; 0# = o ; 1# = i ; isCommutativeRing = F2.isField }
ringE = record { Carrier = K ; _≈_ = _≡_ ; _+_ = _+₄_ ; _*_ = _*₄_ ; -_ = -₄_ ; 0# = k0 ; 1# = k1 ; isCommutativeRing = isField₄ }

RF = CommutativeRing.commutativeSemiring ringF
RE = CommutativeRing.commutativeSemiring ringE

open import Tensor.PartitionRankExtension RF RE
import Tensor.PartitionRank RF as PF
import Tensor.PartitionRank RE as PE
open import Tensor.Finite RF using () renaming (Tensor to TensorF)
open import Tensor.Finite RE using () renaming (Tensor to TensorE)

private
  all4 : (P : K → Set) → P k0 → P k1 → P kω → P kω+1 → ∀ x → P x
  all4 P a b c d k0 = a
  all4 P a b c d k1 = b
  all4 P a b c d kω = c
  all4 P a b c d kω+1 = d

  λ₀ : K → F2.F
  λ₀ x = coord x zero

setup : Setup 2
setup = record
  { ι = embed ; ι-cong = cong embed ; ι-0 = refl
  ; ι-+ = F2.all2 _ (F2.all2 _ refl refl) (F2.all2 _ refl refl)
  ; ι-* = F2.all2 _ (F2.all2 _ refl refl) (F2.all2 _ refl refl)
  ; β = basis ; coord = coord
  ; expand = all4 _ refl refl refl refl
  ; λ′ = λ₀ ; λ-cong = cong λ₀
  ; λ-+ = let r = all4 _ refl refl refl refl in all4 _ (r) (all4 _ refl refl refl refl) (all4 _ refl refl refl refl) (all4 _ refl refl refl refl)
  ; λ-scale = F2.all2 _ (all4 _ refl refl refl refl) (all4 _ refl refl refl refl)
  ; λ-1 = refl }

-- 𝔽₄-certificate of the constant tensor (1,1) on one leg of dimension 2.
ones : TensorF (2 ∷ [])
ones _ = i

termE : PE.Term (2 ∷ [])
termE = record { mask = true , tt ; nonempty = tt ; a = λ _ → kω ; b = λ _ → kω+1 }

certE : PE.PR 1 (λ x → embed (ones x))
certE = PE.cons termE (PE.nil (λ _ → refl)) λ
  { (zero , tt) → refl ; (suc zero , tt) → refl }

-- Descended certificate: two terms over 𝔽₂.
certF : PF.PR 2 ones
certF = descendι setup certE

-- The two 𝔽₂-terms of the descent.
a-coords : PF.Term.a (splitTerm setup termE zero) (zero , tt) ≡ o
a-coords = refl

b-values : PF.Term.b (splitTerm setup termE zero) tt ≡ i
b-values = refl

a-coords₁ : PF.Term.a (splitTerm setup termE (suc zero)) (zero , tt) ≡ i
a-coords₁ = refl

b-values₁ : PF.Term.b (splitTerm setup termE (suc zero)) tt ≡ i
b-values₁ = refl
