{-# OPTIONS --safe --without-K #-}

-- Pigeonhole step of the Garnir relation.
--
-- Entries of A lie in column j of a Young tableau with ℓ rows, entries of B in column j+1.
-- Within a column the row index is injective.  If |A| + |B| > ℓ, some A-entry and some
-- B-entry share a row, so a transposition of S_{A∪B} fixes the tabloid {ct}.
-- References: James, LNM 682, §7; Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirPigeonhole where

open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Base as ℕ
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt; join)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (pigeonhole; join-splitAt; <⇒≢)
open import Data.Product.Base using (∃₂; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Negation using (contradiction)

module _ {a b ℓ} (rA : Fin a → Fin ℓ) (rB : Fin b → Fin ℓ) where

  -- combined row function on Fin (a + b)
  rows : Fin (a + b) → Fin ℓ
  rows x = [ rA , rB ] (splitAt a x)

  private
    rows-inj₁ : ∀ {x i} → splitAt a x ≡ inj₁ i → rows x ≡ rA i
    rows-inj₁ p = cong [ rA , rB ] p

    rows-inj₂ : ∀ {x k} → splitAt a x ≡ inj₂ k → rows x ≡ rB k
    rows-inj₂ p = cong [ rA , rB ] p

    pos-inj₁ : ∀ {x i} → splitAt a x ≡ inj₁ i → x ≡ i ↑ˡ b
    pos-inj₁ {x} p = trans (sym (join-splitAt a b x)) (cong (join a b) p)

    pos-inj₂ : ∀ {x k} → splitAt a x ≡ inj₂ k → x ≡ a ↑ʳ k
    pos-inj₂ {x} p = trans (sym (join-splitAt a b x)) (cong (join a b) p)

    go : (∀ {i k} → rA i ≡ rA k → i ≡ k) → (∀ {i k} → rB i ≡ rB k → i ≡ k) →
         ∀ x y → x Fin.< y → rows x ≡ rows y → ∀ sx sy → splitAt a x ≡ sx → splitAt a y ≡ sy →
         ∃₂ λ (i : Fin a) (k : Fin b) → rA i ≡ rB k
    go injA injB x y x<y eq (inj₁ i) (inj₁ j) px py =
      contradiction (trans (pos-inj₁ px) (trans (cong (_↑ˡ b) (injA (trans (sym (rows-inj₁ px)) (trans eq (rows-inj₁ py))))) (sym (pos-inj₁ py)))) (<⇒≢ x<y)
    go injA injB x y x<y eq (inj₁ i) (inj₂ k) px py =
      i , k , trans (sym (rows-inj₁ px)) (trans eq (rows-inj₂ py))
    go injA injB x y x<y eq (inj₂ k) (inj₁ i) px py =
      i , k , sym (trans (sym (rows-inj₂ px)) (trans eq (rows-inj₁ py)))
    go injA injB x y x<y eq (inj₂ k) (inj₂ l) px py =
      contradiction (trans (pos-inj₂ px) (trans (cong (a ↑ʳ_) (injB (trans (sym (rows-inj₂ px)) (trans eq (rows-inj₂ py))))) (sym (pos-inj₂ py)))) (<⇒≢ x<y)

  -- columns are injective in the row index; more than ℓ entries force a shared row
  garnir-pigeonhole : (∀ {i k} → rA i ≡ rA k → i ≡ k) → (∀ {i k} → rB i ≡ rB k → i ≡ k) →
    ℓ ℕ.< a + b → ∃₂ λ (i : Fin a) (k : Fin b) → rA i ≡ rB k
  garnir-pigeonhole injA injB lt with pigeonhole lt rows
  ... | x , y , x<y , eq = go injA injB x y x<y eq (splitAt a x) (splitAt a y) refl refl
