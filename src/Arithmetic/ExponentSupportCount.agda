{-# OPTIONS --safe --without-K #-}
-- Support counting for the n-th power of a polynomial with s terms.
-- The terms carry exponents e₁,…,eₛ.  A monomial of the n-th power has the
-- exponent  Σ cᵢ·eᵢ  for a count vector c with each cᵢ ≤ n.  So the exponents
-- occurring lie in a list of length (n+1)^s: the support has at most (n+1)^s elements.
module Arithmetic.ExponentSupportCount where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_; map; _++_; length; concat; allFin)
open import Data.List.Properties using (length-++; length-map; length-tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-allFin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
import Data.Vec.Base
open import Data.List.Relation.Unary.Any using (here; there)

-- Exponents  i·e + (rest)  for i ∈ {0..n}, rest from the remaining terms.
exps : ℕ → List ℕ → List ℕ
exps n []       = 0 ∷ []
exps n (e ∷ es) = concat (map (λ (i : Fin (suc n)) → map (λ r → toℕ i * e + r) (exps n es)) (allFin (suc n)))

-- Exponent of a count vector.
expOf : ∀ {n s} → Vec (Fin (suc n)) s → Vec ℕ s → ℕ
expOf [] [] = 0
expOf (i ∷ c) (e ∷ es) = toℕ i * e + expOf c es

length-concat-map : ∀ {A B : Set} (f : A → List B) (L : ℕ) → (∀ x → length (f x) ≡ L) →
  ∀ xs → length (concat (map f xs)) ≡ length xs * L
length-concat-map f L h [] = refl
length-concat-map f L h (x ∷ xs) = trans (length-++ (f x) {concat (map f xs)})
  (trans (cong₂ _+_ (h x) (length-concat-map f L h xs)) refl)

-- The support has at most (n+1)^s elements.
length-exps : ∀ n es → length (exps n es) ≡ suc n ^ length es
length-exps n [] = refl
length-exps n (e ∷ es) = trans
  (length-concat-map (λ i → map (λ r → toℕ i * e + r) (exps n es)) (suc n ^ length es)
    (λ i → trans (length-map _ (exps n es)) (length-exps n es)) (allFin (suc n)))
  (cong (_* suc n ^ length es) (length-tabulate {n = suc n} (λ i → i)))

-- Every monomial of the n-th power has its exponent in the list.
∈-concat-map : ∀ {A B : Set} (f : A → List B) {x xs y} → x ∈ xs → y ∈ f x → y ∈ concat (map f xs)
∈-concat-map f (here refl) y∈ = ∈-++⁺ˡ y∈
∈-concat-map f (there x∈) y∈ = ∈-++⁺ʳ _ (∈-concat-map f x∈ y∈)

covers : ∀ {n s} (c : Vec (Fin (suc n)) s) (es : Vec ℕ s) →
  expOf c es ∈ exps n (Data.Vec.Base.toList es)
covers [] [] = here refl
covers {n} (i ∷ c) (e ∷ es) = ∈-concat-map _ (∈-allFin i) (∈-map⁺ _ (covers c es))
