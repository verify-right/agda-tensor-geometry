{-# OPTIONS --safe --without-K #-}
-- Right distributivity and right congruence of the flattening instance.
--
-- `AdmissibleFunctional` requires ⊗ to be additive only in its first argument.  For the
-- flattening instance the Kronecker product is bilinear, so
--   ⊗-distribʳ   S ⊗ (T ⊞ U) ≈ (S ⊗ T) ⊞ (S ⊗ U)
--   ⊗-congʳ′     U ≈ U′ → S ⊗ U ≈ S ⊗ U′
-- hold as well, by the same `recast` lemmas as the left-hand laws.  They are proved for the
-- instance and packaged as `rightBilinear`; the abstract interface is unchanged.
-- Use: expanding a tensor power (⊞ᵢ Sᵢ)^⊗n into word products, `Tensor.AdmissibleRightBilinear.pow-expand`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AdmissibleFlatteningRight {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (a b : ℕ) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_^_)
open import Data.Nat.Properties using (^-distribˡ-+-*)
open import Data.Fin.Base using (remQuot)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Tensor.AdmissibleFlattening isField inverse nontrivial a b using (flattening)
open import Tensor.AdmissibleRightBilinear flattening using (RightBilinear)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field)
open import Tensor.AdmissibleFlattening isField inverse nontrivial a b
  using (kron; recast; recast-≈; recast-+; _≈′_; Pow′)
open import LinearAlgebra.RankSum isField inverse nontrivial using (_+M_)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring (Field)) as KR

private
  module Fd = CommutativeRing (Field)

-- Bilinearity of the plain Kronecker product in the second argument, entrywise.
private
  pair-+ : ∀ {m n p r} (A : Matrix m n) (B C : Matrix p r)
    (x : Fin m × Fin p) (y : Fin n × Fin r) →
    KR.pair A (B +M C) x y ≡ (KR.pair A B x y ⊕ KR.pair A C x y)
  pair-+ A B C (i , k) (j , l) = Fd.distribˡ _ _ _

⊗-distribʳ : ∀ {n m} (S : Pow′ n) (T U : Pow′ m) →
  kron {n} {m} S (T +M U) ≈′ (kron {n} {m} S T +M kron {n} {m} S U)
⊗-distribʳ {n} {m} S T U i j =
  trans (recast-≈ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m))
          (λ x y → pair-+ S T U (remQuot {a ^ n} (a ^ m) x) (remQuot {b ^ n} (b ^ m) y)) i j)
        (recast-+ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m)) (S KR.⊗ T) (S KR.⊗ U) i j)

⊗-congʳ′ : ∀ {n m} {S : Pow′ n} {U U′ : Pow′ m} → U ≈′ U′ → kron {n} {m} S U ≈′ kron {n} {m} S U′
⊗-congʳ′ {n} {m} e = recast-≈ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m))
  (λ x y → cong (_ Fd.*_) (e _ _))

rightBilinear : RightBilinear
rightBilinear = record
  { ⊗-congʳ = λ {n} {m} S e → ⊗-congʳ′ {n} {m} {S} e
  ; ⊗-distribʳ = λ {n} {m} S T U → ⊗-distribʳ {n} {m} S T U
  }
