{-# OPTIONS --safe --without-K #-}
-- A term of multiplicity a against an arbitrary finite sum.
-- A list entry (b,v) selects b copies of the labelled term v.
module Arithmetic.MixtureComparison where

open import Arithmetic.MonomialCone
open import Arithmetic.MonomialDuality
open import Arithmetic.MonomialPowers
open import Arithmetic.TypeScaling
open import Arithmetic.Multinomial using (sum; multinomial)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Product.Base using (∃; _×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst₂)

private variable d : ℕ

Mixture : ℕ → Set
Mixture d = List (ℕ × Word d)

counts : Mixture d → List ℕ
counts = map proj₁

terms : ℕ → Mixture d → Word d
terms k [] = unit
terms k ((b , v) ∷ xs) = power (b * k) v ∙ terms k xs

base : Mixture d → Word d
base [] = unit
base ((b , v) ∷ xs) = power b v ∙ base xs

private
  flatten : ∀ i j (x : Word d) → power i (power j x) ≡ power (j * i) x
  flatten i j x = trans (nested i j x) (cong (λ n → power n x) (N.*-comm i j))

  expand : ∀ k (xs : Mixture d) → power k (base xs) ≡ terms k xs
  expand zero [] = refl
  expand (suc k) [] = trans (unitˡ (power k unit)) (expand k [])
  expand k ((b , v) ∷ xs) = trans (distribute k (power b v) (base xs))
    (cong₂ _∙_ (flatten k b v) (expand k xs))

TypeCertificate : List (Rule d) → ℕ → Word d → Mixture d → Word d → ℕ → Set
TypeCertificate S a u xs c k =
  let ms = scale k (counts xs)
      n = sum ms
  in Le S (c ∙ power n u) (c ∙ terms k xs) ×
     a ^ n ≤ suc n ^ length ms * multinomial ms

mixture : ∀ {S : List (Rule d)} a (u : Word d) (xs : Mixture d) →
  Entropy a (counts xs) →
  Universal S (power (sum (counts xs)) u) (base xs) →
  ∃ λ j → ∃ λ c → ∀ m → TypeCertificate S a u xs c (m * suc j)
mixture {S = S} a u xs entropy h with complete {S = S} {power (sum (counts xs)) u} {base xs} h
... | j , c , p = j , c , proof
  where
  ms = counts xs
  n = sum ms
  proof : ∀ m → TypeCertificate S a u xs c (m * suc j)
  proof m = subst₂ (Le S)
    (cong (c ∙_) (trans (nested m (suc j) (power n u))
      (trans (flatten k n u) (cong (λ l → power l u) (sym (total k ms))))))
    (cong (c ∙_) (trans (nested m (suc j) (base xs)) (expand k xs)))
    (raise {w = c} {power (suc j) (power n u)} {power (suc j) (base xs)} p m) ,
    copies a (scale k ms) (repeat-entropy a ms k entropy)
    where k = m * suc j
