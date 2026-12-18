{-# OPTIONS --safe --without-K #-}
-- Coefficient chains of a product arrangement as flat matrices.
--
-- `ProductChainDifferential.Coef A B` is an νA × μB matrix, where νA = nullity of the constraints of A (it does not
-- depend on B) and μB likewise. Flattening the blocks over subsets by `Finite.SubsetBlocks` turns a family
-- c(A, B) into one a × b matrix, with a = Σ_A νA, b = Σ_B μB (`flatten`), and `unflatten` is its inverse.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.FlatCoefficients {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Bool.Base using (false)
open import Data.Vec.Base using (replicate)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong₂; trans; sym)
open import Finite.SubsetBlocks using (Subset; total; inject; locate; inject-locate; locate-inject)
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU)
import Presentation.TensorIntersection isField inverse nontrivial as TI
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (Coef)

-- Block sizes: νA depends on A only, μB on B only (`TensorIntersection.νR`, `νS` read one argument).
νA : Subset m → ℕ
νA A = TI.νR (stackU Rs A) (stackU Ss (replicate m′ false))

μB : Subset m′ → ℕ
μB B = TI.νS (stackU Rs (replicate m false)) (stackU Ss B)

a b : ℕ
a = total νA
b = total μB

Flat : Set
Flat = Fin a → Fin b → Fin q

flatten : (∀ A B → Coef A B) → Flat
flatten c i j = c (proj₁ (locate νA i)) (proj₁ (locate μB j)) (proj₂ (locate νA i)) (proj₂ (locate μB j))

unflatten : Flat → ∀ A B → Coef A B
unflatten f A B k l = f (inject νA A k) (inject μB B l)

unflatten-flatten : ∀ c A B k l → unflatten (flatten c) A B k l ≡ c A B k l
unflatten-flatten c A B k l =
  cong₂ (λ pa pb → c (proj₁ pa) (proj₁ pb) (proj₂ pa) (proj₂ pb)) (locate-inject νA A k) (locate-inject μB B l)

flatten-unflatten : ∀ f i j → flatten (unflatten f) i j ≡ f i j
flatten-unflatten f i j = cong₂ f (inject-locate νA i) (inject-locate μB j)
