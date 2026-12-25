{-# OPTIONS --safe --without-K #-}
module Arithmetic.ClassCount where

-- Pigeonhole on classes.  A list xs whose elements are classified by
-- f : A → ℕ with values at most r splits into the classes
--     class k = filter (f x ≟ k),      length xs = Σ_{k ≤ r} length (class k),
-- so the first maximiser k* ≤ r of k ↦ length (class k) satisfies
--     length xs ≤ (r+1) · length (class k*).

open import Arithmetic.EnergyCounting using (argmax; argmax-≤; argmax-max)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (_≟_; +-mono-≤; ≤-refl; ≤-trans; ≤-reflexive; +-suc; +-comm; +-identityʳ; m<1+n⇒m<n∨m≡n; <⇒≢; <⇒≤; n<1+n; ≤-<-trans; <-irrefl)
open import Data.List.Base using (List; []; _∷_; filter; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; trans; sym)
open import Data.Empty using (⊥; ⊥-elim)

-- Σ_{k<n} g k
sumTo : ℕ → (ℕ → ℕ) → ℕ
sumTo zero    g = 0
sumTo (suc n) g = sumTo n g + g n

sumTo-bound : ∀ n (g : ℕ → ℕ) M → (∀ k → k < n → g k ≤ M) → sumTo n g ≤ n * M
sumTo-bound zero    g M h = z≤n
sumTo-bound (suc n) g M h =
  ≤-trans
    (+-mono-≤ (sumTo-bound n g M (λ k k<n → h k (≤-trans k<n (<⇒≤ (n<1+n n)))))
              (h n (n<1+n n)))
    (≤-reflexive (+-comm (n * M) M))

private
  len-yes : ∀ {A : Set} {P : A → Set} (P? : ∀ y → Dec (P y)) {x : A} xs → P x
    → length (filter P? (x ∷ xs)) ≡ suc (length (filter P? xs))
  len-yes P? {x} xs p with P? x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p p)

  len-no : ∀ {A : Set} {P : A → Set} (P? : ∀ y → Dec (P y)) {x : A} xs → (P x → ⊥)
    → length (filter P? (x ∷ xs)) ≡ length (filter P? xs)
  len-no P? {x} xs ¬p with P? x
  ... | yes p = ⊥-elim (¬p p)
  ... | no _  = refl

module _ {A : Set} (f : A → ℕ) where

  cls : ℕ → List A → ℕ
  cls k xs = length (filter (λ x → f x ≟ k) xs)

  cls-≡ : ∀ k x xs → f x ≡ k → cls k (x ∷ xs) ≡ suc (cls k xs)
  cls-≡ k x xs e = len-yes {P = λ y → f y ≡ k} (λ y → f y ≟ k) xs e

  cls-≢ : ∀ k x xs → f x ≢ k → cls k (x ∷ xs) ≡ cls k xs
  cls-≢ k x xs ne = len-no {P = λ y → f y ≡ k} (λ y → f y ≟ k) xs ne

  sum-out : ∀ n x xs → n ≤ f x → sumTo n (λ k → cls k (x ∷ xs)) ≡ sumTo n (λ k → cls k xs)
  sum-out zero    x xs _ = refl
  sum-out (suc n) x xs n<fx =
    cong₂ _+_ (sum-out n x xs (<⇒≤ n<fx)) (cls-≢ n x xs (λ e → <-irrefl (sym e) n<fx))

  sum-in : ∀ n x xs → f x < n → sumTo n (λ k → cls k (x ∷ xs)) ≡ suc (sumTo n (λ k → cls k xs))
  sum-in zero    x xs ()
  sum-in (suc n) x xs fx<sn with m<1+n⇒m<n∨m≡n fx<sn
  ... | inj₁ fx<n =
    trans (cong₂ _+_ (sum-in n x xs fx<n) (cls-≢ n x xs (λ e → <-irrefl e fx<n))) refl
  ... | inj₂ e =
    trans (cong₂ _+_ (sum-out n x xs (≤-reflexive (sym e))) (cls-≡ n x xs e))
          (+-suc (sumTo n (λ k → cls k xs)) (cls n xs))

  -- The classes below r+1 cover xs.
  length≤sumTo : ∀ r xs → All (λ x → f x ≤ r) xs → length xs ≤ sumTo (suc r) (λ k → cls k xs)
  length≤sumTo r []       []         = z≤n
  length≤sumTo r (x ∷ xs) (fx≤r ∷ a) =
    ≤-trans (s≤s (length≤sumTo r xs a)) (≤-reflexive (sym (sum-in (suc r) x xs (s≤s fx≤r))))

  -- Pigeonhole: some class k* ≤ r holds at least a (r+1)-th of xs.
  class-pigeonhole : ∀ r xs → All (λ x → f x ≤ r) xs
    → length xs ≤ suc r * cls (argmax (λ k → cls k xs) r) xs
  class-pigeonhole r xs a =
    ≤-trans (length≤sumTo r xs a)
      (sumTo-bound (suc r) (λ k → cls k xs) _
         (λ k k<sr → argmax-max (λ j → cls j xs) r k
            (≤-trans (≤-reflexive refl) (m<1+n⇒≤ k<sr))))
    where
    m<1+n⇒≤ : ∀ {a b} → a < suc b → a ≤ b
    m<1+n⇒≤ (s≤s h) = h
