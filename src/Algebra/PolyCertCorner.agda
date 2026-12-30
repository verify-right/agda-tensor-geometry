{-# OPTIONS --safe --without-K #-}
-- A signed comparison p ≥ q. If the upper value of p reaches the
-- lower value of q, the lower corner satisfies p + 1/N ≥ q.
module Algebra.PolyCertCorner where

open import Algebra.PolyCertInterval
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; suc)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; []; _∷_)

Row : Set → Set
Row I = Expr I × Expr I

module _ {I : Set} where
  Fits : ℕ → ℕ → (I → ℕ) → Row I → Set
  Fits N b t (p , q) =
    N * (den b p * num b t q) ≤ N * (den b q * num b t p) + den b q * den b p

  budget : ℕ → ℕ → ℕ → List (Row I) → ℕ
  budget N M h [] = 0
  budget N M h ((p , q) ∷ rs) = N * lip M h p + budget N M h rs

private
  rearrange : ∀ b N e → b * (N * e) ≡ N * (b * e)
  rearrange = solve-∀
  commute : ∀ N d L → N * (d * L) ≡ d * (N * L)
  commute = solve-∀
  expand : ∀ N a l e → N * (a * (l + e)) ≡ N * (a * l) + a * (N * e)
  expand = solve-∀

  small : ∀ b N e d L → 1 ≤ b → b * e ≤ d * L → N * L ≤ b → N * e ≤ d
  small (suc b) N e d L _ he hL = *-cancelˡ-≤ (suc b)
    (≤-trans (≤-reflexive (rearrange (suc b) N e))
    (≤-trans (*-monoʳ-≤ N he)
    (≤-trans (≤-reflexive (commute N d L))
    (≤-trans (*-monoʳ-≤ d hL) (≤-reflexive (*-comm d (suc b)))))))

  transfer : ∀ {b d l u C L} N a z → 1 ≤ b → Range b d l u C L → N * L ≤ b →
             z ≤ a * u → N * z ≤ N * (a * l) + a * d
  transfer {b} {d} {l} {_} {_} {L} N a z bp (bound e refl _ w) hL ok =
    ≤-trans (*-monoʳ-≤ N ok) (≤-trans (≤-reflexive (expand N a l e))
      (+-monoʳ-≤ _ (*-monoʳ-≤ a (small b N e d L bp w hL))))

corner : ∀ {I : Set} N b M h (t : I → ℕ) (p q : Expr I) →
  1 ≤ b → (∀ i → t i + h ≤ b * M) → N * lip M h p ≤ b →
  den b p * num b t q ≤ den b q * num b (λ i → t i + h) p →
  Fits N b t (p , q)
corner N b M h t p q bp hi = transfer N (den b q) (den b p * num b t q) bp (range b M h t hi p)
