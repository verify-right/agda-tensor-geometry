{-# OPTIONS --safe --without-K #-}
-- Harder–Narasimhan filtration of F₂² for the weights (3/5, 1/5, 1/5) on the three lines.
-- Degree D(x) = 5 Σ_ℓ w_ℓ dim (x ∧ ℓ) = 3 dim(x∧A) + dim(x∧B) + dim(x∧C), rank = dim:
--   D(0)=0, D(A)=3, D(B)=D(C)=1, D(T)=5.  D is supermodular (checked case by case below).
-- Slopes from 0: A has 3, B and C have 1, T has 5/2, so A is the greatest maximal-slope subobject;
-- then [A,T] has slope 2 < 3 and is semistable. The HN filtration is 0 < A < T with slopes 3, 2,
-- i.e. grades 3/5 and 2/5 after dividing by 5. This is the Cornut example (finite experiment),
-- Computed by the verified scan (`HN.FiniteProducer.producer`) and `HN.Series.hn`.
module HN.M3Example where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (_≤?_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Lattice.M3Example
open import Relation.Binary.Lattice.Bundles using (module Lattice)
open Lattice L using (_≤_)
import HN.FiniteProducer
import HN.Series
open import Lattice.Valued L using (Strict)
open import Lattice.Valued L using (module Valuation)

D : M3 → ℤ
D O = + 0
D A = + 3
D B = + 1
D C = + 1
D T = + 5

D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)
D-super O O = toWitness {a? = (D O + D O) ≤? (D (O ∧ O) + D (O ∨ O))} _
D-super O A = toWitness {a? = (D O + D A) ≤? (D (O ∧ A) + D (O ∨ A))} _
D-super O B = toWitness {a? = (D O + D B) ≤? (D (O ∧ B) + D (O ∨ B))} _
D-super O C = toWitness {a? = (D O + D C) ≤? (D (O ∧ C) + D (O ∨ C))} _
D-super O T = toWitness {a? = (D O + D T) ≤? (D (O ∧ T) + D (O ∨ T))} _
D-super A O = toWitness {a? = (D A + D O) ≤? (D (A ∧ O) + D (A ∨ O))} _
D-super A A = toWitness {a? = (D A + D A) ≤? (D (A ∧ A) + D (A ∨ A))} _
D-super A B = toWitness {a? = (D A + D B) ≤? (D (A ∧ B) + D (A ∨ B))} _
D-super A C = toWitness {a? = (D A + D C) ≤? (D (A ∧ C) + D (A ∨ C))} _
D-super A T = toWitness {a? = (D A + D T) ≤? (D (A ∧ T) + D (A ∨ T))} _
D-super B O = toWitness {a? = (D B + D O) ≤? (D (B ∧ O) + D (B ∨ O))} _
D-super B A = toWitness {a? = (D B + D A) ≤? (D (B ∧ A) + D (B ∨ A))} _
D-super B B = toWitness {a? = (D B + D B) ≤? (D (B ∧ B) + D (B ∨ B))} _
D-super B C = toWitness {a? = (D B + D C) ≤? (D (B ∧ C) + D (B ∨ C))} _
D-super B T = toWitness {a? = (D B + D T) ≤? (D (B ∧ T) + D (B ∨ T))} _
D-super C O = toWitness {a? = (D C + D O) ≤? (D (C ∧ O) + D (C ∨ O))} _
D-super C A = toWitness {a? = (D C + D A) ≤? (D (C ∧ A) + D (C ∨ A))} _
D-super C B = toWitness {a? = (D C + D B) ≤? (D (C ∧ B) + D (C ∨ B))} _
D-super C C = toWitness {a? = (D C + D C) ≤? (D (C ∧ C) + D (C ∨ C))} _
D-super C T = toWitness {a? = (D C + D T) ≤? (D (C ∧ T) + D (C ∨ T))} _
D-super T O = toWitness {a? = (D T + D O) ≤? (D (T ∧ O) + D (T ∨ O))} _
D-super T A = toWitness {a? = (D T + D A) ≤? (D (T ∧ A) + D (T ∨ A))} _
D-super T B = toWitness {a? = (D T + D B) ≤? (D (T ∧ B) + D (T ∨ B))} _
D-super T C = toWitness {a? = (D T + D C) ≤? (D (T ∧ C) + D (T ∨ C))} _
D-super T T = toWitness {a? = (D T + D T) ≤? (D (T ∧ T) + D (T ∨ T))} _

strict : Strict dimension
strict {O} {O} _ _ = refl
strict {O} {A} _ ()
strict {O} {B} _ ()
strict {O} {C} _ ()
strict {O} {T} _ ()
strict {A} {O} ()
strict {A} {A} _ _ = refl
strict {A} {B} ()
strict {A} {C} ()
strict {A} {T} _ ()
strict {B} {O} ()
strict {B} {A} ()
strict {B} {B} _ _ = refl
strict {B} {C} ()
strict {B} {T} _ ()
strict {C} {O} ()
strict {C} {A} ()
strict {C} {B} ()
strict {C} {C} _ _ = refl
strict {C} {T} _ ()
strict {T} {O} ()
strict {T} {A} ()
strict {T} {B} ()
strict {T} {C} ()
strict {T} {T} _ _ = refl
_≟_ : (x y : M3) → Dec (x ≡ y)
O ≟ O = yes refl
O ≟ A = no (λ ())
O ≟ B = no (λ ())
O ≟ C = no (λ ())
O ≟ T = no (λ ())
A ≟ O = no (λ ())
A ≟ A = yes refl
A ≟ B = no (λ ())
A ≟ C = no (λ ())
A ≟ T = no (λ ())
B ≟ O = no (λ ())
B ≟ A = no (λ ())
B ≟ B = yes refl
B ≟ C = no (λ ())
B ≟ T = no (λ ())
C ≟ O = no (λ ())
C ≟ A = no (λ ())
C ≟ B = no (λ ())
C ≟ C = yes refl
C ≟ T = no (λ ())
T ≟ O = no (λ ())
T ≟ A = no (λ ())
T ≟ B = no (λ ())
T ≟ C = no (λ ())
T ≟ T = yes refl

dec≤ : ∀ x y → Dec (x ≤ y)
dec≤ x y = x ≟ (x ∧ y)

elems : List M3
elems = O ∷ A ∷ B ∷ C ∷ T ∷ []

cover : ∀ y → Any (y ≡_) elems
cover O = here refl
cover A = there (here refl)
cover B = there (there (here refl))
cover C = there (there (there (here refl)))
cover T = there (there (there (there (here refl))))

D-cong : ∀ {x y} → x ≡ y → D x ≡ D y
D-cong = cong D

module P = HN.FiniteProducer L
module Sr = HN.Series L
open Sr.Core dimension strict D D-cong D-super using (hn; breakpoints; HN)

producer = P.producer dimension strict D D-cong D-super dec≤ elems cover

O≤T : O ≤ T
O≤T = refl

series : HN O T
series = hn producer O T O≤T

-- The HN filtration of the weighted three-line example: 0 < A < T.
breakpoints-are : breakpoints series ≡ A ∷ T ∷ []
breakpoints-are = refl
