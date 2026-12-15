{-# OPTIONS --safe --without-K #-}
-- The product of two finite setoids is finite: `Probability.Finite.Finite` for the pointwise product setoid, with
-- size |S|·|T|, and the direct product of groups (stdlib `Algebra.Construct.DirectProduct`) as a finite group.
-- Proof of `once`: the pairs equal to (x₁,x₂) in `cartesianProduct xs ys` number
-- count p xs · count q ys = 1 · 1, where p, q decide equality with x₁, x₂ (`count-cartesian`).
module Group.FiniteProduct where

open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; _++_; map; cartesianProduct)
open import Data.Product.Base using (_×_; _,_)
open import Data.Product.Relation.Binary.Pointwise.NonDependent using (×-setoid)
open import Relation.Nullary.Decidable using (does; _×?_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Finite using (Finite)
open import Probability.ListTotals using (total-cartesian)
import Data.Product.Relation.Binary.Pointwise.NonDependent as PW
open import Relation.Binary.Definitions using (Decidable)
open import Probability.FixedWeight using (total; count; count-none; count-++; count-map; count-cong)

-- The count of a conjunction over a Cartesian product is the product of the counts.
count-cartesian : ∀ {A B : Set} (p : A → Bool) (q : B → Bool) xs ys →
  count (λ { (a , b) → p a ∧ q b }) (cartesianProduct xs ys) ≡ count p xs * count q ys
count-cartesian p q [] ys = refl
count-cartesian p q (x ∷ xs) ys = trans (count-++ _ (map (x ,_) ys) (cartesianProduct xs ys))
  (trans (cong₂ _+_ (row x) (count-cartesian p q xs ys)) (sym (NP.*-distribʳ-+ (count q ys) (if p x then 1 else 0) (count p xs))))
  where
  row : ∀ a → count (λ { (a′ , b) → p a′ ∧ q b }) (map (a ,_) ys) ≡ (if p a then 1 else 0) * count q ys
  row a = trans (count-map _ (a ,_) ys) (gate (p a))
    where
    gate : ∀ t → count (λ b → t ∧ q b) ys ≡ (if t then 1 else 0) * count q ys
    gate true = trans (count-cong (λ _ → refl) ys) (sym (NP.+-identityʳ _))
    gate false = count-none _ (λ _ → refl) ys

-- The product of finite setoids.
module _ {ℓ ℓ′} {S : Setoid _ ℓ} {T : Setoid _ ℓ′} (FS : Finite S) (FT : Finite T) where
  private
    module FS = Finite FS
    module FT = Finite FT

  _⊗_ : Finite (×-setoid S T)
  _⊗_ = record
    { elements = cartesianProduct FS.elements FT.elements
    ; _≟_ = λ { (a , b) (c , d) → (FS._≟_ a c) ×? (FT._≟_ b d) }
    ; once = λ { (a , b) → trans (count-cartesian (λ c → does (FS._≟_ a c)) (λ d → does (FT._≟_ b d)) FS.elements FT.elements)
        (cong₂ _*_ (FS.once a) (FT.once b)) }
    }

  -- Sums over the product are iterated sums.
  sum-⊗ : ∀ (g : Setoid.Carrier S × Setoid.Carrier T → ℕ) →
    Finite.sum _⊗_ g ≡ FS.sum (λ a → FT.sum (λ b → g (a , b)))
  sum-⊗ g = total-cartesian g FS.elements FT.elements
