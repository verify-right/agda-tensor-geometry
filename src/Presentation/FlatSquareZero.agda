{-# OPTIONS --safe --without-K #-}
-- The flat A-side differential squares to zero: dA · dA = 0.
--
-- Entry block (A, A′): Σ_{A″} D(A,A″) D(A″,A′) T(A,A″)·T(A″,A′). A term vanishes if D(A″,A′) = 0; otherwise A″ ⊆ A′
-- (`D-sup`) and T(A,A″)·T(A″,A′) = T(A,A′) (`KernelSubset.T-compose`). So the block is (Σ_{A″} D D) T(A,A′) = 0 by
-- `DeletionMatrix.DD`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.FlatSquareZero {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (lookup; _∷_)
import Data.Nat.Base
open import Data.Empty using (⊥-elim)
open import Data.Fin.Properties using (_≟_; any?)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans; sym)
open import Finite.SubsetBlocks using (Subset; inject; locate; inject-locate)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.FlatDifferential isField inverse nontrivial Rs Ss using (T; dA; dA-inject)
open import Presentation.KernelSubset isField inverse nontrivial Rs using (Sub; T-compose)
open import Presentation.DeletionMatrix Field using (D; D-sup; DD; sumV; sumV-cong; sumV-0)
import Finite.SubsetBlocksSum Field as SB
import Polynomial.IntegerSolver Field as S
open S using (_:+_; _:*_; :-_; _:=_)
open import Matrix.Base (CommutativeRing.semiring Field) using (sum; sum-cong-≋; sum-zero; *-distribˡ-sum; *-distribʳ-sum)
open CommutativeRing Field using (_*_; _+_; 0#; zeroˡ; zeroʳ; +-identityʳ)

import Presentation.SignDiagonal Field as SD
open SD using (D-zero-or-sub; sumV-scaleʳ)

block-square : ∀ (A A′ A″ : Subset m) (k : Fin (νA A)) (l : Fin (νA A′)) →
  sum {νA A″} (λ x → dA (inject νA A k) (inject νA A″ x) * dA (inject νA A″ x) (inject νA A′ l)) ≡ (D A A″ * D A″ A′) * T A A′ k l
block-square A A′ A″ k l = trans (sum-cong-≋ {νA A″} (λ x → cong₂ _*_ (dA-inject A A″ k x) (dA-inject A″ A′ x l))) (by (D-zero-or-sub A″ A′))
  where
  by : D A″ A′ ≡ 0# ⊎ Sub A″ A′ →
    sum {νA A″} (λ x → (D A A″ * T A A″ k x) * (D A″ A′ * T A″ A′ x l)) ≡ (D A A″ * D A″ A′) * T A A′ k l
  by (inj₁ z) = trans (sum-cong-≋ {νA A″} (λ x → trans (cong (λ y → (D A A″ * T A A″ k x) * (y * T A″ A′ x l)) z)
      (trans (cong ((D A A″ * T A A″ k x) *_) (zeroˡ _)) (zeroʳ _))))
    (trans (sum-zero (νA A″)) (sym (trans (cong (λ y → (D A A″ * y) * T A A′ k l) z) (trans (cong (λ y → y * T A A′ k l) (zeroʳ _)) (zeroˡ _)))))
  by (inj₂ sub) = trans (sum-cong-≋ {νA A″} (λ x → S.solve 4 (λ X t Y u → (X :* t) :* (Y :* u) := (X :* Y) :* (t :* u)) refl
        (D A A″) (T A A″ k x) (D A″ A′) (T A″ A′ x l)))
    (trans (sym (*-distribˡ-sum {νA A″} (D A A″ * D A″ A′) (λ x → T A A″ k x * T A″ A′ x l)))
      (cong ((D A A″ * D A″ A′) *_) (T-compose A {A″} {A′} sub k l)))

dA-square-inject : ∀ (A A′ : Subset m) (k : Fin (νA A)) (l : Fin (νA A′)) →
  sum {a} (λ x → dA (inject νA A k) x * dA x (inject νA A′ l)) ≡ 0#
dA-square-inject A A′ k l = trans (SB.sum-blocks νA (λ x → dA (inject νA A k) x * dA x (inject νA A′ l)))
  (trans (sumV-cong (λ A″ → block-square A A′ A″ k l))
    (trans (sumV-scaleʳ (λ A″ → D A A″ * D A″ A′) (T A A′ k l))
      (trans (cong (λ y → y * T A A′ k l) (DD A A′)) (zeroˡ _))))

dA-square : ∀ (i j : Fin a) → sum {a} (λ x → dA i x * dA x j) ≡ 0#
dA-square i j = trans (cong₂ (λ u v → sum {a} (λ x → dA u x * dA x v)) (sym (inject-locate νA i)) (sym (inject-locate νA j)))
  (dA-square-inject (proj₁ (locate νA i)) (proj₁ (locate νA j)) (proj₂ (locate νA i)) (proj₂ (locate νA j)))
