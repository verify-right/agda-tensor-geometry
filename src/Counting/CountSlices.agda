{-# OPTIONS --safe --without-K #-}
-- Slicing a count over a product (Fubini) and congruence of counts.
--   count (A × B) R = Σ_{b} count A (λ a → R (a , b))                       (`count-slices`)
--   P ⇔ Q pointwise  ⟹  count P = count Q                                    (`count-cong`)
--   (∀ i. f i ≤ g i)  ⟹  Σ f ≤ Σ g                                           (`sum-mono`)
-- `count-slices` is `Counting.CountConvolution.count-pairs` with the two sums exchanged.
module Counting.CountSlices where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)
open import Relation.Nullary using (does; Dec)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Counting.Finite using (Finite; size; to; count; indicator)
open import Counting.CountProduct using (finite-×)
open import Counting.CountConvolution using (count-pairs)

count-slices : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) {p} {R : A × B → Set p} (R? : ∀ ab → Dec (R ab)) →
  count (finite-× EA EB) R? ≡ sum {size EB} (λ j → count EA (λ a → R? (a , to EB j)))
count-slices EA EB R? = trans (count-pairs EA EB R?)
  (∑-comm {m = size EA} {n = size EB} (λ i j → indicator (does (R? (to EA i , to EB j)))))

count-cong : ∀ {A : Set} (E : Finite A) {p q} {P : A → Set p} {Q : A → Set q} (P? : ∀ a → Dec (P a)) (Q? : ∀ a → Dec (Q a)) →
  (∀ a → does (P? a) ≡ does (Q? a)) → count E P? ≡ count E Q?
count-cong E P? Q? e = sum-cong-≋ {n = size E} (λ i → cong indicator (e (to E i)))

sum-mono : ∀ n {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum {n} f ≤ sum {n} g
sum-mono zero    e = NP.≤-refl
sum-mono (suc n) e = NP.+-mono-≤ (e Fin.zero) (sum-mono n (λ i → e (Fin.suc i)))
  where import Data.Fin.Base as Fin
