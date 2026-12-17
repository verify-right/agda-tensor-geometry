{-# OPTIONS --safe --without-K #-}
-- Product arrangements and the signed tensor rule for the deletion matrix.
--
-- Subsets of {0,…,m+n−1} are pairs of subsets of {0,…,m−1} and {0,…,n−1}: `split` and concatenation `_++_` are
-- mutually inverse (`split-++`, `++-split`) and cardinality is additive (`size-++`).
-- Under this bijection the deletion matrix `Presentation.DeletionMatrix.D` of the product is the graded tensor
-- product of the factors (`D-++`):
--   D(A ++ B, A′ ++ B′) = D(A, A′) δ(B, B′) + σ(A, A′) D(B, B′),
-- with σ the diagonal sign matrix σ(A, A) = (−1)^{|A|} (`σ-diag`), i.e. d = d_A ⊗ 1 + σ_A ⊗ d_B. Deleting the t-th
-- index of A gives sign (−1)^t, and the u-th index of B gives (−1)^{|A|+u}: the σ factor.
-- Reference: the Koszul sign rule for tensor products of complexes, e.g. C. A. Weibel, An Introduction to
-- Homological Algebra, Cambridge University Press, 1994, §2.7.
open import Algebra.Bundles using (CommutativeRing)
module Presentation.ProductSubsets {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Presentation.DeletionMatrix R using (Subset; δ; D)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; :-_)

split : ∀ m {n} → Subset (m +ℕ n) → Subset m × Subset n
split zero v = [] , v
split (suc m) (b ∷ v) = (b ∷ proj₁ (split m v)) , proj₂ (split m v)

split-++ : ∀ {m n} (A : Subset m) (B : Subset n) → split m (A ++ B) P.≡ (A , B)
split-++ [] B = P.refl
split-++ (b ∷ A) B rewrite split-++ A B = P.refl

++-split : ∀ m {n} (v : Subset (m +ℕ n)) → proj₁ (split m v) ++ proj₂ (split m v) P.≡ v
++-split zero v = P.refl
++-split (suc m) (b ∷ v) = P.cong (b ∷_) (++-split m v)

size : ∀ {m} → Subset m → ℕ
size [] = 0
size (false ∷ v) = size v
size (true ∷ v) = suc (size v)

size-++ : ∀ {m n} (A : Subset m) (B : Subset n) → size (A ++ B) P.≡ size A +ℕ size B
size-++ [] B = P.refl
size-++ (false ∷ A) B = size-++ A B
size-++ (true ∷ A) B = P.cong suc (size-++ A B)

-- The grading sign: σ(A, A′) = (−1)^{|A|} δ(A, A′).
σ : ∀ {m} → Subset m → Subset m → Carrier
σ [] [] = 1#
σ (false ∷ V) (false ∷ W) = σ V W
σ (false ∷ V) (true ∷ W) = 0#
σ (true ∷ V) (false ∷ W) = 0#
σ (true ∷ V) (true ∷ W) = - σ V W

sgn : ℕ → Carrier
sgn zero = 1#
sgn (suc k) = - sgn k

σ-diag : ∀ {m} (A : Subset m) → σ A A ≈ sgn (size A)
σ-diag [] = refl
σ-diag (false ∷ A) = σ-diag A
σ-diag (true ∷ A) = -‿cong (σ-diag A)

δ-++ : ∀ {m n} (A A′ : Subset m) (B B′ : Subset n) → δ (A ++ B) (A′ ++ B′) ≈ δ A A′ * δ B B′
δ-++ [] [] B B′ = sym (*-identityˡ _)
δ-++ (false ∷ A) (false ∷ A′) B B′ = δ-++ A A′ B B′
δ-++ (false ∷ A) (true ∷ A′) B B′ = sym (zeroˡ _)
δ-++ (true ∷ A) (false ∷ A′) B B′ = sym (zeroˡ _)
δ-++ (true ∷ A) (true ∷ A′) B B′ = δ-++ A A′ B B′

D-++ : ∀ {m n} (A A′ : Subset m) (B B′ : Subset n) →
  D (A ++ B) (A′ ++ B′) ≈ D A A′ * δ B B′ + σ A A′ * D B B′
D-++ [] [] B B′ = sym (trans (+-cong (zeroˡ _) (*-identityˡ _)) (+-identityˡ _))
D-++ (false ∷ A) (false ∷ A′) B B′ = D-++ A A′ B B′
D-++ (false ∷ A) (true ∷ A′) B B′ = trans (δ-++ A A′ B B′) (sym (trans (+-cong refl (zeroˡ _)) (+-identityʳ _)))
D-++ (true ∷ A) (false ∷ A′) B B′ = sym (trans (+-cong (zeroˡ _) (zeroˡ _)) (+-identityʳ 0#))
D-++ (true ∷ A) (true ∷ A′) B B′ = trans (-‿cong (D-++ A A′ B B′))
  (S.solve 4 (λ a b s e → :- (a :* b :+ s :* e) := (:- a) :* b :+ (:- s) :* e) refl (D A A′) (δ B B′) (σ A A′) (D B B′))
