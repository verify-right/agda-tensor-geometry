{-# OPTIONS --safe --without-K #-}
-- Exact integers versus modular representations, with an explicit reconstruction bound.
--
-- An integer known to satisfy ∣z∣ ≤ F is determined by its residue modulo any M with 2F < M
-- (`unique-reconstruction`): two such integers that agree modulo M differ by a multiple of M of absolute
-- value at most 2F < M, so the multiple is 0. This is the sizes statement behind modular computation. For
-- the entries of a product of 2^k × 2^k integer matrices with entries bounded by B, the final entries are
-- bounded by F = 2^k · B² (`final-entry-bound`, a dot product of 2^k terms whose entries, as list
-- members, are bounded by B; via `Arithmetic.LowErrorDot.bound-dot-∈`), so
--     `strassen-modulus`   any modulus M > 2 · 2^k · B² determines every entry of the product.
-- Compare the two representations of Strassen's recursion (`Algebra.StrassenCost`):
--     exact integers     intermediates up to E k B = 16^k B²: their bit size grows by about 4 bits per level;
--     modular            intermediates stay below M, with M only 2^(k+1) B² + 1: about 1 bit per level.
-- `modulus-vs-exact`: the required modulus 2 · final-bound is at most twice the exact growth bound; the exact
-- factor 8^k separating the two bounds is `Algebra.StrassenCost.growth-gap`. A product M of
-- several smaller moduli reaches the same bound at the reconstruction cost recorded in
-- `Arithmetic.CRTBudget`.
-- Scope. This is a statement about sizes. That residues of Strassen's scheme computed modulo M agree with the
-- reduction of the exact result is the statement that reduction mod M is a ring homomorphism applied to
-- `Algebra.StrassenCorrect` over ℤ/M; it is not restated here.
module Arithmetic.ModularRepresentation where

import Data.Nat.Base
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _^_) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Integer.Base using (ℤ; +_; ∣_∣) renaming (_+_ to _+ᶻ_; _-_ to _-ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣⇒∣ᵤ)
open import Data.List.Base using (List; length)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Data.List.Membership.Propositional using (_∈_)
open import Arithmetic.HeightCalculus using (Bound; bound-+; bound-neg; bound-mono; dot)
open import Arithmetic.LowErrorDot using (bound-dot-∈)
open import Algebra.StrassenCost using (E; final-bound; growth-closed; growth-gap)

-- A natural number below M that M divides is 0.
small-divisible : ∀ M n → ND._∣_ M n → n < M → n ≡ 0
small-divisible M zero _ _ = PE.refl
small-divisible M (suc n) div lt = ⊥-elim (ND.>⇒∤ lt div)
  where open import Data.Empty using (⊥-elim)

-- Integers bounded by F that agree modulo M > 2F are equal.
unique-reconstruction : ∀ (M F : ℕ) (z z′ : ℤ) → Bound F z → Bound F z′ → + M ∣ (z -ᶻ z′) → 2 *ₙ F < M → z ≡ z′
unique-reconstruction M F z z′ bz bz′ div lt = ZP.i-j≡0⇒i≡j z z′ (ZP.∣i∣≡0⇒i≡0 (small-divisible M ∣ z -ᶻ z′ ∣ (∣⇒∣ᵤ div) small))
  where
  bw : ∣ z -ᶻ z′ ∣ ≤ₙ F +ₙ F
  bw = bound-+ z (-ᶻ′ z′) bz (bound-neg z′ bz′)
    where open import Data.Integer.Base using () renaming (-_ to -ᶻ′)
  two : F +ₙ F ≡ 2 *ₙ F
  two = PE.sym (PE.cong (F +ₙ_) (NP.+-identityʳ F))
  small : ∣ z -ᶻ z′ ∣ < M
  small = NP.≤-trans (Data.Nat.Base.s≤s bw) (NP.≤-trans (Data.Nat.Base.s≤s (NP.≤-reflexive two)) lt)

-- The final entries of a product of 2^k × 2^k integer matrices.
final-entry-bound : ∀ k B (xs ys : List ℤ) → length xs ≡ 2 ^ k → (∀ {x} → x ∈ xs → Bound B x) →
                    (∀ {y} → y ∈ ys → Bound B y) → Bound (final-bound k B) (dot xs ys)
final-entry-bound k B xs ys len hx hy =
  bound-mono {x = dot xs ys} (NP.≤-reflexive (PE.trans (PE.cong (_*ₙ (B *ₙ B)) len) PE.refl)) (bound-dot-∈ xs ys B B hx hy)

-- Any modulus above twice the final bound determines every entry of the product.
strassen-modulus : ∀ k B M (z z′ : ℤ) → Bound (final-bound k B) z → Bound (final-bound k B) z′ →
                   + M ∣ (z -ᶻ z′) → 2 *ₙ final-bound k B < M → z ≡ z′
strassen-modulus k B M z z′ = unique-reconstruction M (final-bound k B) z z′

-- The modulus requirement is below twice the exact intermediate growth, by the exact factor 8^k.
modulus-vs-exact : ∀ k B → 2 *ₙ final-bound k B ≤ₙ 2 *ₙ E k B
modulus-vs-exact k B = NP.*-monoʳ-≤ 2 (PE.subst (final-bound k B ≤ₙ_) (PE.sym exact) step)
  where
  exact : E k B ≡ 8 ^ k *ₙ final-bound k B
  exact = PE.trans (growth-closed k B) (growth-gap k B)
  instance _ = NP.m^n≢0 8 k
  step : final-bound k B ≤ₙ 8 ^ k *ₙ final-bound k B
  step = NP.m≤n*m (final-bound k B) (8 ^ k)
