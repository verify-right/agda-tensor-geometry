{-# OPTIONS --safe --without-K #-}
-- Extreme values of counts: a count is positive if some point satisfies P, and equals the
-- size of the enumeration exactly when every point satisfies P.
module Counting.CountExtremes where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-0-commutativeMonoid; suc-injective; ≤-refl; ≤-trans; m≤n+m; +-mono-≤; 1+n≰n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Unary using (Pred; Decidable)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
open import Counting.Finite using (Finite; size; to; from; strictlyInverseˡ; strictlyInverseʳ; count; indicator)

private
  ind≤1 : ∀ b → indicator b ≤ 1
  ind≤1 true = ≤-refl
  ind≤1 false = z≤n

  sum≤ : ∀ n (b : Fin n → Bool) → sum {n} (λ i → indicator (b i)) ≤ n
  sum≤ zero b = z≤n
  sum≤ (suc n) b = +-mono-≤ (ind≤1 (b zero)) (sum≤ n (λ i → b (suc i)))

  sum-suc : ∀ n (f : Fin (suc n) → ℕ) → sum {suc n} f ≡ f zero + sum {n} (λ i → f (suc i))
  sum-suc n f = refl

  sum-true : ∀ n (b : Fin n → Bool) → (∀ i → b i ≡ true) → sum {n} (λ i → indicator (b i)) ≡ n
  sum-true zero b _ = refl
  sum-true (suc n) b t = trans (sum-suc n (λ i → indicator (b i)))
    (cong₂ _+_ (cong indicator (t zero)) (sum-true n (λ i → b (suc i)) (λ i → t (suc i))))

  sum-pos : ∀ n (b : Fin n → Bool) i → b i ≡ true → 1 ≤ sum {n} (λ i → indicator (b i))
  sum-pos (suc n) b zero t = subst (1 ≤_) (sym (sum-suc n (λ i → indicator (b i))))
    (subst (λ x → 1 ≤ indicator x + sum {n} (λ i → indicator (b (suc i)))) (sym t) (s≤s z≤n))
  sum-pos (suc n) b (suc i) t = subst (1 ≤_) (sym (sum-suc n (λ i → indicator (b i))))
    (≤-trans (sum-pos n (λ j → b (suc j)) i t) (m≤n+m _ _))

  step : ∀ x r n → r ≤ n → indicator x + r ≡ suc n → x ≡ true × r ≡ n
  step true r n _ e = refl , suc-injective e
  step false r n le e = ⊥-elim (1+n≰n (subst (_≤ n) e le))

  sum-full : ∀ n (b : Fin n → Bool) → sum {n} (λ i → indicator (b i)) ≡ n → ∀ i → b i ≡ true
  sum-full (suc n) b e zero = proj₁ (step (b zero) _ n (sum≤ n (λ k → b (suc k))) (trans (sym (sum-suc n (λ i → indicator (b i)))) e))
  sum-full (suc n) b e (suc j) = sum-full n (λ k → b (suc k))
    (proj₂ (step (b zero) _ n (sum≤ n (λ k → b (suc k))) (trans (sym (sum-suc n (λ i → indicator (b i)))) e))) j

does-true : ∀ {a} {A : Set a} (d : Dec A) → A → does d ≡ true
does-true (yes _) _ = refl
does-true (no ¬a) a = ⊥-elim (¬a a)

true-does : ∀ {a} {A : Set a} (d : Dec A) → does d ≡ true → A
true-does (yes a) _ = a
true-does (no _) ()

module _ {X : Set} (E : Finite X) {p} {P : Pred X p} (P? : Decidable P) where

  count-positive : ∀ x → P x → 1 ≤ count E P?
  count-positive x px = sum-pos (size E) (λ i → does (P? (to E i))) (from E x)
    (does-true (P? (to E (from E x))) (subst P (sym (strictlyInverseˡ E x)) px))

  count-all : (∀ x → P x) → count E P? ≡ size E
  count-all all = sum-true (size E) (λ i → does (P? (to E i))) (λ i → does-true (P? _) (all _))

  all-count : count E P? ≡ size E → ∀ x → P x
  all-count e x = subst P (strictlyInverseˡ E x)
    (true-does (P? (to E (from E x))) (sum-full (size E) (λ i → does (P? (to E i))) e (from E x)))
