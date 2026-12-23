{-# OPTIONS --safe --without-K #-}
-- Counting the true points of a Boolean predicate on `Fin n`.
--
-- `cnt S` is the number of `x` with `S x ≡ true`, defined by recursion on `n`.
-- Two laws are used for counting connected components:
--   `cnt-clear`  removing one true point lowers the count by one;
--   `cnt-≤`      an injection between true sets gives `cnt P ≤ cnt Q` (pigeonhole).
module Combinatorics.FinCount where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

ind : Bool → ℕ
ind true = 1
ind false = 0

cnt : ∀ {n} → (Fin n → Bool) → ℕ
cnt {zero} S = 0
cnt {suc n} S = ind (S fz) + cnt (λ i → S (fs i))

-- Pointwise equal predicates have equal counts.
cnt-cong : ∀ {n} {S T : Fin n → Bool} → (∀ x → S x ≡ T x) → cnt S ≡ cnt T
cnt-cong {zero} e = refl
cnt-cong {suc n} {S} {T} e =
  trans (cong (λ b → ind b + cnt (λ i → S (fs i))) (e fz)) (cong (ind (T fz) +_) (cnt-cong (λ i → e (fs i))))

-- Set the point y to false.
clear : ∀ {n} → (Fin n → Bool) → Fin n → Fin n → Bool
clear S fz fz = false
clear S fz (fs x) = S (fs x)
clear S (fs y) fz = S fz
clear S (fs y) (fs x) = clear (λ i → S (fs i)) y x

clear-self : ∀ {n} (S : Fin n → Bool) (y : Fin n) → clear S y y ≡ false
clear-self S fz = refl
clear-self S (fs y) = clear-self (λ i → S (fs i)) y

fs-≢ : ∀ {n} {x y : Fin n} → ¬ (x ≡ y) → ¬ (fs x ≡ fs y)
fs-≢ ne refl = ne refl

clear-other : ∀ {n} (S : Fin n → Bool) (y x : Fin n) → ¬ (y ≡ x) → clear S y x ≡ S x
clear-other S fz fz ne = ⊥-elim (ne refl)
clear-other S fz (fs x) ne = refl
clear-other S (fs y) fz ne = refl
clear-other S (fs y) (fs x) ne = clear-other (λ i → S (fs i)) y x (λ { refl → ne refl })

-- Removing a true point lowers the count by one.
cnt-clear : ∀ {n} (S : Fin n → Bool) (y : Fin n) → S y ≡ true → cnt S ≡ suc (cnt (clear S y))
cnt-clear S fz e = cong (λ b → ind b + cnt (λ i → S (fs i))) e
cnt-clear S (fs y) e =
  trans (cong (ind (S fz) +_) (cnt-clear (λ i → S (fs i)) y e)) (+-suc (ind (S fz)) _)

-- Injections between true sets (pigeonhole).
cnt-≤ : ∀ {m n} (P : Fin m → Bool) (Q : Fin n → Bool) (f : Fin m → Fin n)
  → (∀ x → P x ≡ true → Q (f x) ≡ true)
  → (∀ x y → P x ≡ true → P y ≡ true → f x ≡ f y → x ≡ y)
  → cnt P ≤ cnt Q
cnt-≤ {zero} P Q f hP hI = z≤n
cnt-≤ {suc m} {n} P Q f hP hI = go (P fz) refl
  where
  tailP : Fin m → Bool
  tailP i = P (fs i)
  tailInj : ∀ x y → P (fs x) ≡ true → P (fs y) ≡ true → f (fs x) ≡ f (fs y) → x ≡ y
  tailInj x y px py e = fs-inj (hI (fs x) (fs y) px py e)
    where fs-inj : ∀ {k} {a b : Fin k} → fs a ≡ fs b → a ≡ b
          fs-inj refl = refl
  go : ∀ b → P fz ≡ b → cnt P ≤ cnt Q
  go false e =
    subst (λ k → k ≤ cnt Q) (sym (cong (λ b → ind b + cnt tailP) e))
      (cnt-≤ tailP Q (λ i → f (fs i)) (λ x px → hP (fs x) px) tailInj)
  go true e =
    subst₂ _≤_ (sym (cong (λ b → ind b + cnt tailP) e)) (sym (cnt-clear Q (f fz) (hP fz e)))
      (s≤s (cnt-≤ tailP (clear Q (f fz)) (λ i → f (fs i)) hP' tailInj))
    where
    hP' : ∀ x → P (fs x) ≡ true → clear Q (f fz) (f (fs x)) ≡ true
    hP' x px = trans (clear-other Q (f fz) (f (fs x)) (λ q → fz≢fs (hI fz (fs x) e px q))) (hP (fs x) px)
      where fz≢fs : ∀ {k} {y : Fin k} → ¬ (fz ≡ fs y)
            fz≢fs ()

-- The constant true predicate has n points.
cnt-true : ∀ n → cnt {n} (λ _ → true) ≡ n
cnt-true zero = refl
cnt-true (suc n) = cong suc (cnt-true n)
