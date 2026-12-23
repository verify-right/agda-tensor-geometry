{-# OPTIONS --safe --without-K #-}
-- Multinomial coefficients as iterated binomial coefficients (imports no ATG module).
--
--   multinomial []       = 1
--   multinomial (m ∷ ms) = C(m + Σ ms, m) · multinomial ms
--
-- Main result (`multinomial-factorial`):  multinomial ms · ∏ mᵢ! = (Σ ms)!.
-- It extends C(n,k)·k!·(n−k)! = n! (`choose-factorial`, from stdlib `Data.Nat.Combinatorics`
-- divisibility `[n∸k]!k!∣n!`) along the list.
-- Reference: R. P. Stanley, Enumerative Combinatorics Vol. 1, 2nd ed., §1.2 (multinomial coefficients).
module Arithmetic.Multinomial where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.DivMod using (m/n*n≡m)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Combinatorics using (_C_; nCk≡n!/k![n-k]!; [n∸k]!k!∣n!)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)

sum : List ℕ → ℕ
sum [] = 0
sum (m ∷ ms) = m + sum ms

product-factorials : List ℕ → ℕ
product-factorials [] = 1
product-factorials (m ∷ ms) = m ! * product-factorials ms

multinomial : List ℕ → ℕ
multinomial [] = 1
multinomial (m ∷ ms) = ((m + sum ms) C m) * multinomial ms

-- C(n,k) · (k! · (n−k)!) = n!.
choose-factorial : ∀ n k → k ≤ n → (n C k) * (k ! * (n ∸ k) !) ≡ n !
choose-factorial n k k≤n =
  trans (cong (_* (k ! * (n ∸ k) !)) (nCk≡n!/k![n-k]! k≤n))
        (m/n*n≡m {n !} {k ! * (n ∸ k) !} {{k !* (n ∸ k) !≢0}}
          (subst (_∣ n !) (*-comm ((n ∸ k) !) (k !)) ([n∸k]!k!∣n! k≤n)))

multinomial-factorial : ∀ ms → multinomial ms * product-factorials ms ≡ sum ms !
multinomial-factorial [] = refl
multinomial-factorial (m ∷ ms) = begin
  (binom * mult) * (m ! * P)    ≡⟨ arr binom mult (m !) P ⟩
  binom * (m ! * (mult * P))    ≡⟨ cong (λ t → binom * (m ! * t)) (multinomial-factorial ms) ⟩
  binom * (m ! * s !)           ≡⟨ cong (λ t → binom * (m ! * t !)) (sym (m+n∸m≡n m s)) ⟩
  binom * (m ! * (m + s ∸ m) !) ≡⟨ choose-factorial (m + s) m (m≤m+n m s) ⟩
  (m + s) !                 ∎
  where
  open ≡-Reasoning
  s = sum ms
  binom = (m + s) C m
  mult = multinomial ms
  P = product-factorials ms
  arr : ∀ c a f b → c * a * (f * b) ≡ c * (f * (a * b))
  arr = solve-∀
