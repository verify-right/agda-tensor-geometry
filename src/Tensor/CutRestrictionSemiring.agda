{-# OPTIONS --safe --without-K #-}
-- The restriction-class semiring of matrices over 𝔽_q and its Strassen preorder.
--
-- Carrier: matrices of any size.  A ≈ B when A ≼ B and B ≼ A (`Tensor.CutSpectrum`).
-- Operations: ⊕ = block diagonal sum `diag`, ⊗ = Kronecker product, 0 = Id 0, 1 = Id 1.
-- Because rank decides restriction (`Tensor.CutSpectrum.from-rank`), A ≈ B iff rank A = rank B, and
-- rank is additive (`rank-diag`), multiplicative (`kronecker-rank`) and Id k has rank k.  Hence rank
-- is a semiring isomorphism from the classes onto ℕ, and every semiring law follows from the law in ℕ.
-- The preorder ≼ is compatible with ⊕ and ⊗ (`diag-mono`, `⊗-mono`), reflects and bounds by ℕ, so it is
-- a Strassen preorder (`Algebra.StrassenPreorder`), and rank is a monotone homomorphism into (ℕ, ≤).
-- Tensor flattenings enter through `flatten`: `Tensor.CutFlattenMono.rank-flatten-mono`,
-- `Tensor.CutFlattenSum.rank-flatten-direct` and `Tensor.CutFlattenEquality.rank-flatten-kronCut-≡`
-- give the same three facts for tensors across a cut.
-- Reference: V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152,
-- https://doi.org/10.1515/crll.1988.384.102 , §2 (preordered semiring of tensors, spectral points).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutRestrictionSemiring {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Binary.Structures using (IsEquivalence; IsPreorder)
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Structures using (IsCommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder; MonotoneHom)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (kronecker-rank)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import Tensor.CutSpectrum isField inverse nontrivial using (_≼_; ≼-refl; ≼-trans; rank-mono; from-rank; diag; diag-mono; ⊗-mono; rank-diag)

-- Matrices of any size.
Mat : Set
Mat = Σ ℕ λ m → Σ ℕ λ n → Matrix m n

ρ : Mat → ℕ
ρ (_ , _ , A) = Solve.rank A

infix 4 _≲_ _≈_
_≲_ : Mat → Mat → Set
(_ , _ , A) ≲ (_ , _ , B) = A ≼ B

_≈_ : Mat → Mat → Set
x ≈ y = x ≲ y × y ≲ x

_⊞_ _⊠_ : Mat → Mat → Mat
(_ , _ , A) ⊞ (_ , _ , B) = _ , _ , diag A B
(_ , _ , A) ⊠ (_ , _ , B) = _ , _ , A KR.⊗ B

𝟎 𝟏 : Mat
𝟎 = 0 , 0 , Id 0
𝟏 = 1 , 1 , Id 1

ρ-+ : ∀ x y → ρ (x ⊞ y) ≡ ρ x + ρ y
ρ-+ (_ , _ , A) (_ , _ , B) = rank-diag A B

ρ-* : ∀ x y → ρ (x ⊠ y) ≡ ρ x * ρ y
ρ-* (_ , _ , A) (_ , _ , B) = kronecker-rank A B

ρ-0 : ρ 𝟎 ≡ 0
ρ-0 = rank-identity 0

ρ-1 : ρ 𝟏 ≡ 1
ρ-1 = rank-identity 1

-- Rank decides restriction.
≲-ρ : ∀ x y → x ≲ y → ρ x ≤ ρ y
≲-ρ _ _ = rank-mono

ρ-≲ : ∀ x y → ρ x ≤ ρ y → x ≲ y
ρ-≲ (_ , _ , A) (_ , _ , B) = from-rank A B

≈ρ : ∀ {x y} → ρ x ≡ ρ y → x ≈ y
≈ρ {x} {y} e = ρ-≲ x y (NP.≤-reflexive e) , ρ-≲ y x (NP.≤-reflexive (sym e))

ρ≈ : ∀ {x y} → x ≈ y → ρ x ≡ ρ y
ρ≈ {x} {y} (p , q) = NP.≤-antisym (≲-ρ x y p) (≲-ρ y x q)

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence = record
  { refl = λ {x} → ≈ρ {x} refl
  ; sym = λ { (p , q) → q , p }
  ; trans = λ {x} {y} {z} p q → ≈ρ {x} {z} (trans (ρ≈ p) (ρ≈ q)) }

⊞-cong : ∀ {x y u v} → x ≈ y → u ≈ v → (x ⊞ u) ≈ (y ⊞ v)
⊞-cong (p , q) (p′ , q′) = diag-mono p p′ , diag-mono q q′

⊠-cong : ∀ {x y u v} → x ≈ y → u ≈ v → (x ⊠ u) ≈ (y ⊠ v)
⊠-cong (p , q) (p′ , q′) = ⊗-mono p p′ , ⊗-mono q q′

-- Each law holds because rank is a semiring homomorphism into ℕ and ≈ρ reflects ℕ-equations.

isCommutativeSemiring : IsCommutativeSemiring _≈_ _⊞_ _⊠_ 𝟎 𝟏
isCommutativeSemiring = record
  { isSemiring = record
    { isSemiringWithoutAnnihilatingZero = record
      { +-isCommutativeMonoid = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = ≈-isEquivalence ; ∙-cong = ⊞-cong }
            ; assoc = λ x y z → ≈ρ (trans (ρ-+ (x ⊞ y) z) (trans (cong (_+ ρ z) (ρ-+ x y))
                (trans (NP.+-assoc (ρ x) (ρ y) (ρ z)) (trans (cong (ρ x +_) (sym (ρ-+ y z))) (sym (ρ-+ x (y ⊞ z)))))))
            }
          ; identity = (λ x → ≈ρ (trans (ρ-+ 𝟎 x) (cong (_+ ρ x) ρ-0)))
                     , (λ x → ≈ρ (trans (ρ-+ x 𝟎) (trans (cong (ρ x +_) ρ-0) (NP.+-identityʳ (ρ x)))))
          }
        ; comm = λ x y → ≈ρ (trans (ρ-+ x y) (trans (NP.+-comm (ρ x) (ρ y)) (sym (ρ-+ y x))))
        }
      ; *-cong = ⊠-cong
      ; *-assoc = λ x y z → ≈ρ (trans (ρ-* (x ⊠ y) z) (trans (cong (_* ρ z) (ρ-* x y))
          (trans (NP.*-assoc (ρ x) (ρ y) (ρ z)) (trans (cong (ρ x *_) (sym (ρ-* y z))) (sym (ρ-* x (y ⊠ z)))))))
      ; *-identity = (λ x → ≈ρ (trans (ρ-* 𝟏 x) (trans (cong (_* ρ x) ρ-1) (NP.*-identityˡ (ρ x)))))
                   , (λ x → ≈ρ (trans (ρ-* x 𝟏) (trans (cong (ρ x *_) ρ-1) (NP.*-identityʳ (ρ x)))))
      ; distrib =
          (λ x y z → ≈ρ (trans (ρ-* x (y ⊞ z)) (trans (cong (ρ x *_) (ρ-+ y z))
            (trans (NP.*-distribˡ-+ (ρ x) (ρ y) (ρ z))
              (trans (cong₂ _+_ (sym (ρ-* x y)) (sym (ρ-* x z))) (sym (ρ-+ (x ⊠ y) (x ⊠ z))))))))
        , (λ x y z → ≈ρ (trans (ρ-* (y ⊞ z) x) (trans (cong (_* ρ x) (ρ-+ y z))
            (trans (NP.*-distribʳ-+ (ρ x) (ρ y) (ρ z))
              (trans (cong₂ _+_ (sym (ρ-* y x)) (sym (ρ-* z x))) (sym (ρ-+ (y ⊠ x) (z ⊠ x))))))))
      }
    ; zero = (λ x → ≈ρ (trans (ρ-* 𝟎 x) (trans (cong (_* ρ x) ρ-0) (sym ρ-0))))
           , (λ x → ≈ρ (trans (ρ-* x 𝟎) (trans (cong (ρ x *_) ρ-0) (trans (NP.*-zeroʳ (ρ x)) (sym ρ-0)))))
    }
  ; *-comm = λ x y → ≈ρ (trans (ρ-* x y) (trans (NP.*-comm (ρ x) (ρ y)) (sym (ρ-* y x))))
  }

restrictionSemiring : CommutativeSemiring _ _
restrictionSemiring = record { Carrier = Mat ; _≈_ = _≈_ ; _+_ = _⊞_ ; _*_ = _⊠_ ; 0# = 𝟎 ; 1# = 𝟏
                             ; isCommutativeSemiring = isCommutativeSemiring }

ρ-natCast : ∀ n → ρ (natCast restrictionSemiring n) ≡ n
ρ-natCast zero = ρ-0
ρ-natCast (suc n) = trans (ρ-+ 𝟏 (natCast restrictionSemiring n)) (cong₂ _+_ ρ-1 (ρ-natCast n))

isStrassenPreorder : IsStrassenPreorder restrictionSemiring _≲_
isStrassenPreorder = record
  { isPreorder = record
      { isEquivalence = ≈-isEquivalence
      ; reflexive = proj₁
      ; trans = λ {x} {y} {z} p q → ≼-trans p q }
  ; natCast-reflects = λ {n} {m} p → subst₂ _≤_ (ρ-natCast n) (ρ-natCast m) (≲-ρ _ _ p)
  ; natCast-monotone = λ {n} {m} le → ρ-≲ _ _ (subst₂ _≤_ (sym (ρ-natCast n)) (sym (ρ-natCast m)) le)
  ; add-mono = diag-mono
  ; mul-mono = ⊗-mono
  ; bounded = λ x → ρ x , ρ-≲ _ _ (NP.≤-reflexive (sym (ρ-natCast (ρ x))))
  }
  where open import Relation.Binary.PropositionalEquality using (subst₂)

rank-hom : MonotoneHom restrictionSemiring NP.+-*-commutativeSemiring _≲_ _≤_
rank-hom = record
  { φ = ρ ; φ-0 = ρ-0 ; φ-1 = ρ-1 ; φ-+ = ρ-+ ; φ-* = ρ-*
  ; monotone = λ {x} {y} → ≲-ρ x y }
