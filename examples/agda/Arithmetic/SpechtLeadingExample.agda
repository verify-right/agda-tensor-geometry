{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.SpechtLeading, shape (2,2): a = 2 rows, k = 2 columns, words of length 4 over Fin 2.
--
-- For each standard tableau t of shape (2,2) the polytabloid v_t is tabulated over all 16 words,
-- in the order of `wix` (the lexicographic order). The first word with a nonzero coefficient is
-- the word ρ_t of t, with coefficient +1 (S-Lex, `v-pivot`). This is a finite check of the
-- statements proved in general for rectangular shapes; it does not prove them.
--
-- Entries are numbered 0..3 and the boxes column by column: box 0, 1 = column 0, box 2, 3 = column 1.
--   t₁ : rows [0 1 / 2 3]  gives π = (0 2 1 3)
--   t₂ : rows [0 2 / 1 3]  gives π = (0 1 2 3)
module Arithmetic.SpechtLeadingExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; toList)
open import Data.List.Base using (List; []; _∷_; mapMaybe; head)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; ∣_∣)
open import Data.Integer.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does)
open import Data.Empty using (⊥)
open import Data.Bool.Base using (if_then_else_; not)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Perm; wenum; wix)
open import Arithmetic.SpechtVector

private
  d : ℕ
  d = 4

-- t₂ is the identity numbering.
t₂ : Perm 4
t₂ = record { π = λ i → i ; π⁻¹ = λ i → i ; π⁻¹π = λ _ → refl ; ππ⁻¹ = λ _ → refl }

-- t₁ swaps the entries 1 and 2.
swap : Fin 4 → Fin 4
swap zero = zero
swap (suc zero) = suc (suc zero)
swap (suc (suc zero)) = suc zero
swap (suc (suc (suc zero))) = suc (suc (suc zero))

swap-inv : ∀ i → swap (swap i) ≡ i
swap-inv zero = refl
swap-inv (suc zero) = refl
swap-inv (suc (suc zero)) = refl
swap-inv (suc (suc (suc zero))) = refl

t₁ : Perm 4
t₁ = record { π = swap ; π⁻¹ = swap ; π⁻¹π = swap-inv ; ππ⁻¹ = swap-inv }

-- The nonzero coefficients of v_t as pairs (index of the word in lex order, coefficient).
nonzeros : Perm 4 → List (ℕ × ℤ)
nonzeros t = mapMaybe id (toList (tabulate (λ l →
  let c = v 2 2 t (wenum 4 l) in if does (c ≟ + 0) then nothing else just (toℕ l , c))))
  where id = λ x → x

-- Lex-least word of v_t is ρ_t, at index wix ρ_t, with coefficient +1.
lex-least : Perm 4 → Maybe (ℕ × ℤ)
lex-least t = head (nonzeros t)

least-t₁ : lex-least t₁ ≡ just (toℕ (wix (rho 2 2 t₁)) , + 1)
least-t₁ = refl

least-t₂ : lex-least t₂ ≡ just (toℕ (wix (rho 2 2 t₂)) , + 1)
least-t₂ = refl

-- The two lex-least words are different, as S-Ind requires.
least-t₁≠t₂ : rho 2 2 t₁ ≡ rho 2 2 t₂ → ⊥
least-t₁≠t₂ ()
