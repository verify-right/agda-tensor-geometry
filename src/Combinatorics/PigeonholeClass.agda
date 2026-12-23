{-# OPTIONS --safe --without-K #-}
-- Exact pigeonhole bound for colourings of a finite list.
--
-- If every element of a list xs has a colour in a nonempty list j ∷ cs of colours, then some colour
-- class is large: length xs ≤ length (j ∷ cs) · count k xs for some k in the list (`pigeonhole`).
-- The colour list may contain repeats; the bound only weakens. No asymptotics, division or logarithms.
-- Proof: the class sizes sum to at least length xs (`sum-count`), and a sum of n terms is at most
-- n times its largest term (`sum-≤`, `max-exists`).
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary using (DecidableEquality)
module Combinatorics.PigeonholeClass {A C : Set} (c : A → C) (_≟_ : DecidableEquality C) where

open import Data.Nat.Properties hiding (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

ind : {y j : C} → Dec (y ≡ j) → ℕ
ind (yes _) = 1
ind (no _)  = 0

-- Number of elements of xs with colour j.
count : C → List A → ℕ
count j []       = 0
count j (x ∷ xs) = ind (c x ≟ j) + count j xs

sumL : (C → ℕ) → List C → ℕ
sumL f []       = 0
sumL f (j ∷ js) = f j + sumL f js

private
  swap₄ : ∀ a b c d → a + b + (c + d) ≡ (a + c) + (b + d)
  swap₄ = solve-∀

sumL-+ : ∀ (f g : C → ℕ) cs → sumL (λ j → f j + g j) cs ≡ sumL f cs + sumL g cs
sumL-+ f g []       = refl
sumL-+ f g (j ∷ js) = trans (cong (f j + g j +_) (sumL-+ f g js)) (swap₄ (f j) (g j) (sumL f js) (sumL g js))

sum-ind : ∀ y cs → y ∈ cs → 1 ≤ sumL (λ j → ind (y ≟ j)) cs
sum-ind y (j ∷ js) (here refl) with y ≟ y
... | yes _ = s≤s z≤n
... | no ¬p = ⊥-elim (¬p refl)
sum-ind y (j ∷ js) (there m) with y ≟ j
... | yes _ = ≤-trans (sum-ind y js m) (m≤n+m _ 1)
... | no _  = sum-ind y js m

sum-count : ∀ xs cs → All (λ x → c x ∈ cs) xs → length xs ≤ sumL (λ j → count j xs) cs
sum-count []       cs _        = z≤n
sum-count (x ∷ xs) cs (m ∷ ms) = ≤-trans (+-mono-≤ (sum-ind (c x) cs m) (sum-count xs cs ms))
  (≤-reflexive (sym (sumL-+ (λ j → ind (c x ≟ j)) (λ j → count j xs) cs)))

sum-≤ : ∀ (f : C → ℕ) M cs → All (λ j → f j ≤ M) cs → sumL f cs ≤ length cs * M
sum-≤ f M []       _        = z≤n
sum-≤ f M (j ∷ js) (h ∷ hs) = +-mono-≤ h (sum-≤ f M js hs)

-- A colour of largest weight in a nonempty list.
max-exists : ∀ (f : C → ℕ) j cs → ∃ λ j′ → j′ ∈ (j ∷ cs) × All (λ k → f k ≤ f j′) (j ∷ cs)
max-exists f j []       = j , here refl , ≤-refl ∷ []
max-exists f j (k ∷ ks) with max-exists f k ks
... | j′ , m , hs with f j ≤? f j′
...   | yes p = j′ , there m , p ∷ hs
...   | no ¬p = j , here refl , ≤-refl ∷ All.map (λ h → ≤-trans h (<⇒≤ (≰⇒> ¬p))) hs

pigeonhole : ∀ xs j cs → All (λ x → c x ∈ (j ∷ cs)) xs →
  ∃ λ k → k ∈ (j ∷ cs) × length xs ≤ length (j ∷ cs) * count k xs
pigeonhole xs j cs cov with max-exists (λ k → count k xs) j cs
... | k , m , big = k , m , ≤-trans (sum-count xs (j ∷ cs) cov) (sum-≤ (λ k → count k xs) (count k xs) (j ∷ cs) big)

-- The same with an arbitrary colour list, which is nonempty because it contains the colour j₀.
pigeonhole′ : ∀ xs cs j₀ → j₀ ∈ cs → All (λ x → c x ∈ cs) xs →
  ∃ λ k → k ∈ cs × length xs ≤ length cs * count k xs
pigeonhole′ xs (j ∷ cs) j₀ _ cov = pigeonhole xs j cs cov
