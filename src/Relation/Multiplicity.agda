{-# OPTIONS --safe --without-K #-}
-- Witness multiplicities of finite relations.
--
-- A Boolean table R : Fin m → Fin n → Bool has the ℕ-matrix of indicators `Ind R`. The number of
-- witnesses of a composite is the matrix product of indicators (`Ind` is the multiplicity semantics of
-- `Relation.Witness._⨾_` on Fin-indexed tables); parallel composition multiplies multiplicities, which is the
-- Kronecker product. The interchange law is the mixed-product law of `Matrix.Kronecker`.
module Relation.Multiplicity where

open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Finite.Partition using (ind)
import Matrix.Kronecker ℕP.*-+-commutativeSemiring as K
open K using (Matrix; _·_; _⊗_; _≋_; mixed-product; entry)

Ind : ∀ {m n} → (Fin m → Fin n → Bool) → Matrix m n
Ind R i j = ind (R i j)

-- Parallel composition of tables, indexed by Fin (m * p), Fin (n * q).
infixl 8 _∥_
_∥_ : ∀ {m n p q} → (Fin m → Fin n → Bool) → (Fin p → Fin q → Bool) → Fin (m * p) → Fin (n * q) → Bool
_∥_ {m} {n} {p} {q} R S x y = pairB R S (remQuot {m} p x) (remQuot {n} q y)
  where
  pairB : (Fin m → Fin n → Bool) → (Fin p → Fin q → Bool) → Fin m × Fin p → Fin n × Fin q → Bool
  pairB R S (i , k) (j , l) = R i j ∧ S k l

ind-∧ : ∀ a b → ind (a ∧ b) ≡ ind a * ind b
ind-∧ true b = sym (ℕP.*-identityˡ (ind b))
ind-∧ false b = refl

-- Parallel multiplicities multiply: Ind (R ∥ S) = Ind R ⊗ Ind S.
parallel-multiplicity : ∀ {m n p q} (R : Fin m → Fin n → Bool) (S : Fin p → Fin q → Bool) →
  Ind (R ∥ S) ≋ Ind R ⊗ Ind S
parallel-multiplicity {m} {n} {p} {q} R S x y =
  ind-∧ (R (proj₁ (remQuot {m} p x)) (proj₁ (remQuot {n} q y))) (S (proj₂ (remQuot {m} p x)) (proj₂ (remQuot {n} q y)))

-- Interchange: counting witnesses of (R ∥ S) ⨾ (R′ ∥ S′) equals counting those of (R ⨾ R′) ∥ (S ⨾ S′).
interchange-multiplicity : ∀ {m n o p q r} (A : Matrix m n) (B : Matrix p q) (C : Matrix n o) (D : Matrix q r) →
  (A ⊗ B) · (C ⊗ D) ≋ (A · C) ⊗ (B · D)
interchange-multiplicity = mixed-product
