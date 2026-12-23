{-# OPTIONS --safe --without-K #-}
-- A finite set of primes covering several finite lists of primes.
--
-- `collect needs` takes lists fs₁, …, fsₖ of primes and returns a list of
-- pairwise distinct primes that contains every entry of every fsᵢ. It is
-- built by inserting the entries one at a time, skipping those already
-- present. Membership is decided by equality on ℕ, so the result is
-- computable; the tower of Arithmetic.PrimeRadicands is built on it.
module Arithmetic.PrimeSet where

open import Arithmetic.PrimeRadicands using (Distinct)
open import Data.List.Base using (List; []; _∷_)
import Data.Nat.Properties as ℕP
open import Data.List.Membership.DecPropositional ℕP._≟_ using (_∈?_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Unit.Base using (tt)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (yes; no)

-- A set of distinct primes, possibly extended.
Good′ : List ℕ → Set
Good′ qs = Distinct qs × All Prime qs

Extension : List ℕ → List ℕ → Set
Extension fs qs = Σ (List ℕ) λ qs′ → Good′ qs′ × All (_∈ qs′) fs × (∀ {x} → x ∈ qs → x ∈ qs′)

insert : ∀ f qs → Prime f → Good′ qs → Extension (f ∷ []) qs
insert f qs pf (dq , pq) with f ∈? qs
... | yes h = qs , (dq , pq) , h ∷ [] , λ x → x
... | no n = f ∷ qs , ((¬Any⇒All¬ qs n , dq) , pf ∷ pq) , here refl ∷ [] , there

extend : ∀ fs qs → All Prime fs → Good′ qs → Extension fs qs
extend [] qs _ g = qs , g , [] , λ x → x
extend (f ∷ fs) qs (pf ∷ pfs) g with insert f qs pf g
... | qs₁ , g₁ , (f∈ ∷ []) , m₁ with extend fs qs₁ pfs g₁
... | qs₂ , g₂ , cov , m₂ = qs₂ , g₂ , m₂ f∈ ∷ cov , λ x → m₂ (m₁ x)

record Collected (needs : List (List ℕ)) : Set where
  field
    primes  : List ℕ
    good    : Good′ primes
    covers  : All (All (_∈ primes)) needs

collect : ∀ needs → All (All Prime) needs → Collected needs
collect [] [] = record { primes = [] ; good = tt , [] ; covers = [] }
collect (fs ∷ rest) (pfs ∷ prest) with collect rest prest
... | C with extend fs (Collected.primes C) pfs (Collected.good C)
... | qs , g , cov , m = record
  { primes = qs ; good = g
  ; covers = cov ∷ All.map (All.map m) (Collected.covers C) }
