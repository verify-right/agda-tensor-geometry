{-# OPTIONS --safe --without-K #-}
-- The p-adic decomposition d = p^e · u, p ∤ u, of a non-zero integer.
--
-- `NumberTheory.Valuation` factorises |d| = p^e · c with p ∤ c by repeated division. Here the sign is moved
-- into the cofactor: u = ±c. This is the certificate form (`det X ≡ pw p vX ℤ.* u`, `¬ p ∣ u`) used by
-- `Arithmetic.WeightedBasisOptimal`. The exponent e is determined by d (`unique`).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.IntegerValuation (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (_≤_; _^_)
import Data.Nat.Divisibility as ND
import Data.Nat.Properties as NP
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣ᵤ⇒∣; ∣⇒∣ᵤ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import NumberTheory.Valuation q using (factorize; Factorization; factorization; exponent; unit; equation; coprime)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.WeightedBasisOptimal using (module Lemmas)
open Lemmas using (val-le)

p : ℕ
p = suc (suc q)

-- d = p^e · u with p ∤ u.
record Decomposition (d : ℤ) : Set where
  constructor decomposition
  field
    exponent′ : ℕ
    cofactor : ℤ
    equation′ : d ≡ pw p exponent′ ℤ.* cofactor
    coprime′ : ¬ + p ∣ cofactor

private
  pos : ∀ m (F : Factorization m) → Decomposition (+ m)
  pos m F = decomposition (exponent F) (+ unit F)
    (trans (cong +_ (equation F)) (ZP.pos-* (p ^ exponent F) (unit F)))
    (λ d → coprime F (∣⇒∣ᵤ d))

  neg : ∀ {d} → Decomposition d → Decomposition (ℤ.- d)
  neg {d} (decomposition e u eq np) = decomposition e (ℤ.- u)
    (trans (cong ℤ.-_ eq) (ZP.neg-distribʳ-* (pw p e) u))
    (λ d′ → np (∣ᵤ⇒∣ (E.subst (λ t → ND._∣_ p t) (ZP.∣-i∣≡∣i∣ u) (∣⇒∣ᵤ d′))))

-- Negation keeps the exponent.
negate : ∀ {d} → Decomposition d → Decomposition (ℤ.- d)
negate = neg

negate-exponent : ∀ {d} (D : Decomposition d) → Decomposition.exponent′ (negate D) ≡ Decomposition.exponent′ D
negate-exponent D = refl

-- Every non-zero integer has a decomposition.
decompose : ∀ d → d ≢ + 0 → Decomposition d
decompose (+ 0) nz = ⊥-elim (nz refl)
decompose (+ suc m) nz = pos (suc m) (factorize (suc m))
decompose -[1+ m ] nz = neg (pos (suc m) (factorize (suc m)))

-- The exponent does not depend on the decomposition.
unique : ∀ {d} (D D′ : Decomposition d) → Decomposition.exponent′ D ≡ Decomposition.exponent′ D′
unique {d} (decomposition e u eq nu) (decomposition e′ u′ eq′ nu′) = NP.≤-antisym
  (val-le pp u′ nu′ e e′ (divides u (trans (sym eq′′) (trans eq (ZP.*-comm (pw p e) u))) ))
  (val-le pp u nu e′ e (divides u′ (trans (sym eq) (trans eq′ (ZP.*-comm (pw p e′) u′)))))
  where eq′′ = eq′
