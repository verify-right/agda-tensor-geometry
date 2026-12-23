{-# OPTIONS --safe --without-K #-}
-- Counting on a product of finite sets: the count of a product predicate is the product of the counts.
--   count (A × B) (P × Q) = count A P · count B Q        (`count-product`)
-- The enumeration of A × B is `finite-×`, indexed by Fin (|A|·|B|) (`Data.Fin.Properties.*↔×`).
module Counting.CountProduct where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Properties using (*-+-semiring)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (*↔×; remQuot-combine)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (mk↔ₛ′)
open import Function.Properties.Inverse using (↔-trans)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Relation.Nullary using (does)
open import Relation.Nullary.Product using (_×-dec_)
open import Relation.Unary using (Pred; Decidable)
open import Algebra.Properties.Semiring.Sum *-+-semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Counting.Finite using (Finite; size; to; from; strictlyInverseˡ; strictlyInverseʳ; count; indicator; sum-combine)

finite-× : ∀ {A B : Set} → Finite A → Finite B → Finite (A × B)
finite-× A B = record
  { size = size A * size B
  ; enumerate = ↔-trans *↔× (mk↔ₛ′ (λ { (i , j) → to A i , to B j }) (λ { (a , b) → from A a , from B b })
      (λ { (a , b) → cong₂ _,_ (strictlyInverseˡ A a) (strictlyInverseˡ B b) })
      (λ { (i , j) → cong₂ _,_ (strictlyInverseʳ A i) (strictlyInverseʳ B j) })) }

private
  ind-∧ : ∀ a b → indicator (a ∧ b) ≡ indicator a * indicator b
  ind-∧ true  b = sym (NP.*-identityˡ (indicator b))
  ind-∧ false b = refl

count-product : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) {p q} {P : Pred A p} {Q : Pred B q}
  (P? : Decidable P) (Q? : Decidable Q) →
  count (finite-× EA EB) (λ { (a , b) → P? a ×-dec Q? b }) ≡ count EA P? * count EB Q?
count-product {A} {B} EA EB P? Q? = trans (sum-combine (size EA) (size EB) _)
  (trans (sum-cong-≋ {n = size EA} (λ i → sum-cong-≋ {n = size EB} (λ j → cong (λ { (x , y) → indicator (does (P? (to EA x) ×-dec Q? (to EB y))) }) (remQuot-combine i j))))
  (trans (sum-cong-≋ {n = size EA} (λ i → sum-cong-≋ {n = size EB} (λ j → ind-∧ (does (P? (to EA i))) (does (Q? (to EB j))))))
  (trans (sum-cong-≋ {n = size EA} (λ i → sym (*-distribˡ-sum {n = size EB} (a i) b)))
         (sym (*-distribʳ-sum {n = size EA} (sum {size EB} b) a)))))
  where
  a : Fin (size EA) → ℕ
  a i = indicator (does (P? (to EA i)))
  b : Fin (size EB) → ℕ
  b j = indicator (does (Q? (to EB j)))
