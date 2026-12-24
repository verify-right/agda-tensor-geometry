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
open import Presentation.DeletionMatrix R using (Subset; δ; D; sumV; sumV-cong; apply)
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

-- `size` is ∣_∣ of the standard library: the number of entries `true`.
open import Data.Fin.Subset public using () renaming (∣_∣ to size)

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

-- Sums over product subsets split as double sums.
sumV-++ : ∀ {m n} (g : Subset (m +ℕ n) → Carrier) → sumV {m +ℕ n} g ≈ sumV {m} (λ A → sumV {n} (λ B → g (A ++ B)))
sumV-++ {zero} g = refl
sumV-++ {suc m} {n} g = +-cong (sumV-++ {m} {n} (λ v → g (false ∷ v))) (sumV-++ {m} {n} (λ v → g (true ∷ v)))

private
  distrib-sum : ∀ {k} (f g : Subset k → Carrier) → sumV {k} (λ W → f W + g W) ≈ sumV {k} f + sumV {k} g
  distrib-sum {zero} f g = refl
  distrib-sum {suc k} f g = trans (+-cong (distrib-sum {k} (λ W → f (false ∷ W)) (λ W → g (false ∷ W))) (distrib-sum {k} (λ W → f (true ∷ W)) (λ W → g (true ∷ W))))
    (S.solve 4 (λ a b c′ d → (a :+ b) :+ (c′ :+ d) := (a :+ c′) :+ (b :+ d)) refl _ _ _ _)

  sumV-*ˡ : ∀ {k} a (f : Subset k → Carrier) → a * sumV {k} f ≈ sumV {k} (λ W → a * f W)
  sumV-*ˡ {zero} a f = refl
  sumV-*ˡ {suc k} a f = trans (distribˡ a _ _) (+-cong (sumV-*ˡ {k} a _) (sumV-*ˡ {k} a _))

-- The product differential on a chain x of the product (values indexed by A ++ B):
--   (D x)(A ++ B) = Σ_{A′} D(A, A′) x(A′ ++ B) + Σ_{A′} σ(A, A′) Σ_{B′} D(B, B′) x(A′ ++ B′).
open import Presentation.DeletionMatrix R using (δ-apply)

apply-++ : ∀ {m n} (x : Subset (m +ℕ n) → Carrier) (A : Subset m) (B : Subset n) →
  apply D x (A ++ B) ≈ sumV {m} (λ A′ → D A A′ * x (A′ ++ B)) + sumV {m} (λ A′ → σ A A′ * sumV {n} (λ B′ → D B B′ * x (A′ ++ B′)))
apply-++ {m} {n} x A B = trans (sumV-++ {m} {n} (λ v → D (A ++ B) v * x v))
  (trans (sumV-cong {m} (λ A′ → trans (sumV-cong {n} (λ B′ → trans (*-congʳ (D-++ A A′ B B′)) (trans (distribʳ _ _ _) (+-cong (*-assoc _ _ _) (*-assoc _ _ _)))))
                     (trans (distrib-sum {n} _ _) (+-cong (trans (sym (sumV-*ˡ {n} (D A A′) _)) (*-congˡ (δ-apply (λ B′ → x (A′ ++ B′)) B))) (sym (sumV-*ˡ {n} (σ A A′) _))))))
    (distrib-sum {m} _ _))

------------------------------------------------------------------------
-- The chain isomorphism Ĉ(𝒜 ⊠ ℬ) ≅ Ĉ(𝒜) ⊗ Ĉ(ℬ) on chains with values in any set of coefficients.
--
-- A chain of the product is a function on subsets of m + n; a chain of the tensor product a function on pairs.
-- `toPair` and `fromPair` are mutually inverse reindexings (`from-to`, `to-from`). Constraints transport unchanged:
-- the value at A ++ B is the value at (A, B), so f(A ++ B) ∈ A_A ⊗ B_B (`Presentation.TensorIntersection`) is the
-- same condition on both sides. The deletion differential of the product corresponds to d_A ⊗ 1 + σ_A ⊗ d_B
-- (`apply-++`, coordinatewise for vector values).
module Chains {a} (X : Set a) {m n : ℕ} where
  toPair : (Subset (m +ℕ n) → X) → Subset m → Subset n → X
  toPair f A B = f (A ++ B)

  fromPair : (Subset m → Subset n → X) → Subset (m +ℕ n) → X
  fromPair g v = g (proj₁ (split m v)) (proj₂ (split m v))

  to-from : ∀ g A B → toPair (fromPair g) A B P.≡ g A B
  to-from g A B = P.cong (λ p → g (proj₁ p) (proj₂ p)) (split-++ A B)

  from-to : ∀ f v → fromPair (toPair f) v P.≡ f v
  from-to f v = P.cong f (++-split m v)

-- The product differential on a chain of pairs is the graded tensor differential d_A ⊗ 1 + σ_A ⊗ d_B.
differential : ∀ {m n} (g : Subset m → Subset n → Carrier) (A : Subset m) (B : Subset n) →
  apply D (Chains.fromPair Carrier g) (A ++ B) ≈
  sumV {m} (λ A′ → D A A′ * g A′ B) + sumV {m} (λ A′ → σ A A′ * sumV {n} (λ B′ → D B B′ * g A′ B′))
differential {m} {n} g A B = trans (apply-++ (Chains.fromPair Carrier g) A B)
  (+-cong (sumV-cong {m} (λ A′ → *-congˡ (reflexive (Chains.to-from Carrier g A′ B))))
          (sumV-cong {m} (λ A′ → *-congˡ (sumV-cong {n} (λ B′ → *-congˡ (reflexive (Chains.to-from Carrier g A′ B′)))))))
