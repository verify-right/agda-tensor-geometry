{-# OPTIONS --safe --without-K #-}
-- Flattening rank satisfies the regrouping laws up to row and column permutations.
--
-- `Tensor.AdmissibleFlattening.flattening` has F = matrix rank on Pow n = Matrix (a^n) (b^n).
-- Its pointwise equality ≈ cannot satisfy `comm₁`: the Kronecker product commutes only up
-- to the perfect shuffle of rows and columns.  The relation "equal up to permutations of
-- rows and of columns" (`Tensor.KroneckerPerm.Perm`) is coarser, rank-preserving
-- (`Tensor.RankPermutation.rank-perm`), and a congruence for ⊗, but it is not closed under
-- ⊞, so it is not the ≈ of an `AdmissibleFunctional`.  `Tensor.AdmissibleRegrouping2`
-- needs no ⊞-congruence, so it applies:
--   `flatteningRegrouping : Regrouping∼`
-- Each law is the corresponding law of `Tensor.KroneckerPerm`, transported along the
-- re-indexing a^(n+m) = a^n * a^m of `kron` (`Perm-recast`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AdmissibleFlatteningPerm {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (a b : ℕ) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_^_)
open import Data.Nat.Properties using (^-distribˡ-+-*)
open import Data.Product.Base using (_,_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field)
open import Tensor.AdmissibleFlattening isField inverse nontrivial a b using (Pow′; recast; kron; flattening)
open import Tensor.AdmissibleRegrouping2 flattening using (Regrouping∼; F-++; word-bound)
open import Tensor.RankPermutation isField inverse nontrivial as RP using (rank-perm)
import Tensor.KroneckerShuffle as KS

private
  Fld : CommutativeRing _ _
  Fld = Field
  SR = CommutativeRing.commutativeSemiring Fld
import Matrix.Kronecker SR as KR
open import Tensor.KroneckerPerm SR

-- Re-indexing is invisible up to permutation.
Perm-recast : ∀ {m m′ n n′} (e : m ≡ m′) (e′ : n ≡ n′) (M : Matrix m n) → Perm (recast e e′ M) M
Perm-recast refl refl M = Perm-refl

-- kron S U is S ⊗ U up to re-indexing.  The degrees are explicit: a ^ n does not determine n.
Perm-kron : ∀ {n m} (S : Pow′ n) (U : Pow′ m) → Perm (kron {n} {m} S U) (S KR.⊗ U)
Perm-kron {n} {m} S U =
  Perm-recast (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m)) (S KR.⊗ U)

kron-∼ : ∀ {n m} {S S′ : Pow′ n} {U U′ : Pow′ m} → Perm S S′ → Perm U U′ →
  Perm (kron {n} {m} S U) (kron {n} {m} S′ U′)
kron-∼ {n} {m} {S} {S′} {U} {U′} p p′ =
  Perm-trans (Perm-kron {n} {m} S U) (Perm-trans (Perm-⊗ {S = S} {S′} {U} {U′} p p′) (Perm-sym (Perm-kron {n} {m} S′ U′)))

private
  toRB : ∀ {m n} → KS.Bij SR m n → RP.Bij m n
  toRB b = record { to = to ; from = from ; from∘to = from∘to ; to∘from = to∘from } where open KS.Bij b

flatteningRegrouping : Regrouping∼
flatteningRegrouping = record
  { _∼_ = λ {n} → Perm {a ^ n} {b ^ n} {a ^ n} {b ^ n}
  ; ∼-equiv = record { refl = Perm-refl ; sym = Perm-sym ; trans = Perm-trans }
  ; ≈⇒∼ = λ {n} {S} {T} e → perm idB idB (λ i j → CommutativeRing.reflexive Fld (e i j))
  ; F-∼ = λ {n} {S} {T} (perm σ τ e) → rank-perm {a ^ n} {b ^ n} (toRB σ) (toRB τ) S T e
  ; ⊗-congˡ∼ = λ {n} {m} {S} {S′} {U} p → kron-∼ {n} {m} {S} {S′} {U} {U} p Perm-refl
  ; ⊗-congʳ∼ = λ {n} {m} S {U} {U′} p → kron-∼ {n} {m} {S} {S} {U} {U′} Perm-refl p
  ; comm₁ = λ x y → Perm-trans (Perm-kron {1} {1} x y)
      (Perm-trans (shufflePerm x y) (Perm-sym (Perm-kron {1} {1} y x)))
  ; assoc₁ = λ x {m} {l} P Q →
      Perm-trans (Perm-kron {1 ℕ.+ m} {l} (kron {1} {m} x P) Q)
     (Perm-trans (Perm-⊗ (Perm-kron {1} {m} x P) (Perm-refl {A = Q}))
     (Perm-trans (assocPerm x P Q)
     (Perm-trans (Perm-⊗ (Perm-refl {A = x}) (Perm-sym (Perm-kron {m} {l} P Q)))
                 (Perm-sym (Perm-kron {1} {m ℕ.+ l} x (kron {m} {l} P Q))))))
  ; unitˡ = λ {m} P → Perm-trans (Perm-kron {0} {m} _ P) (unitPerm P)
  }


-- Consequences: the bounds of `Tensor.AdmissibleRegrouping2` for flattening rank.
flattening-F-++ = F-++ flatteningRegrouping
flattening-word-bound = word-bound flatteningRegrouping
