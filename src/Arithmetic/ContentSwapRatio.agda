{-# OPTIONS --safe --without-K #-}
-- Contents of boxes and the ratio of squared norms across an adjacent swap in Young's seminormal form.
--
-- The content of the box in row r and column c (counted from 0) is c − r.  If entries j and j+1 of a standard tableau τ
-- lie in boxes of contents c(j) and c(j+1), put  Δ = c(j+1) − c(j).  In Young's seminormal form the squared norm of the
-- basis vector s_τ is a product of factors, one for each pair of entries, and exchanging j and j+1 changes only the
-- factor of that pair, from  Δ/(Δ−1)  to  (Δ+1)/Δ  (as used in Chen–Yuan arXiv:2611.28474v2; theorem numbers not
-- checked against the paper here; the classical statement is Young's seminormal form, see Okounkov–Vershik,
-- Selecta Math. 2 (1996) and Ryom-Hansen arXiv:0904.4243 §2).
-- This module proves the arithmetic of that change:
--
--   (Δ+1)/Δ  =  (1 − 1/Δ²) · Δ/(Δ−1)                                    (`swap-ratio`, `swap-ratio-÷`)
--
-- over ℚ.  The identity needs Δ ≠ 0 (to divide by Δ) and Δ ≠ 1 (to divide by Δ−1); both are explicit hypotheses, given as
-- inverses.  `no-inverse-at-0` and `no-inverse-at-1` show that they cannot be dropped, and `ratio-at-minus-1` shows what
-- happens at Δ = −1: the ratio is 0, i.e. the swapped vector has zero norm (the swap is then not between standard
-- tableaux).  For two boxes in the same row or column Δ = ±1 (adjacent boxes), which is why legal swaps have |Δ| ≥ 2.
-- Contents of the two swapped corners: `Δ-swapped` shows that exchanging the two entries replaces Δ by −Δ.
-- Not covered: the claim that the true Gram–Schmidt norms obey this ratio; that is the Young swap formula and is an
-- explicit hypothesis in `Arithmetic.SeminormalDet`.

module Arithmetic.ContentSwapRatio where

open import Arithmetic.YoungDiagram using (dec)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Tactic.RingSolver as ZS
open import Data.Nat.Base using (ℕ; zero; suc; pred)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _÷_; 1/_; NonZero)
import Data.Rational.Properties as Q
open Q using (*-zeroʳ; *-identityˡ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; _∷_; lookup)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)

private variable
  a : ℕ

------------------------------------------------------------------------
-- Contents

-- Content of the box in row r, column c.
content : ℕ → ℕ → ℤ
content r c = + c ℤ.- + r

-- Content of the last box of row k of the diagram ν (the row is non-empty at a corner).
corner-content : Vec ℕ a → Fin a → ℤ
corner-content ν k = content (toℕ k) (pred (lookup ν k))

-- Δ for the swap of the last two entries: entry j+1 is the last box of row k of ν, entry j the last box of row k′ of ν − e_k.
Δ-top : Vec ℕ a → Fin a → Fin a → ℤ
Δ-top ν k k′ = corner-content ν k ℤ.- corner-content (dec ν k) k′

-- Δ after exchanging the two entries.
Δ-top′ : Vec ℕ a → Fin a → Fin a → ℤ
Δ-top′ ν k k′ = corner-content ν k′ ℤ.- corner-content (dec ν k′) k

private
  lookup-dec-other : ∀ (ν : Vec ℕ a) {k k′} → k ≢ k′ → lookup (dec ν k) k′ ≡ lookup ν k′
  lookup-dec-other (x ∷ ν) {zero}  {zero}   ne = ⊥-elim (ne refl)
  lookup-dec-other (x ∷ ν) {zero}  {suc k′} ne = refl
  lookup-dec-other (x ∷ ν) {suc k} {zero}   ne = refl
  lookup-dec-other (x ∷ ν) {suc k} {suc k′} ne = lookup-dec-other ν (λ e → ne (cong suc e))

neg-sub : ∀ x y → y ℤ.- x ≡ ℤ.- (x ℤ.- y)
neg-sub = ZS.solve-∀

-- Exchanging the two last entries (in different rows) negates Δ.
Δ-swapped : ∀ (ν : Vec ℕ a) {k k′} → k ≢ k′ → Δ-top′ ν k k′ ≡ ℤ.- Δ-top ν k k′
Δ-swapped ν {k} {k′} ne
  rewrite lookup-dec-other ν ne | lookup-dec-other ν (λ e → ne (sym e)) = neg-sub (corner-content ν k) (corner-content ν k′)

------------------------------------------------------------------------
-- The ratio over ℚ

private
  expand₁ : ∀ Δ i → (Δ + 1ℚ) * i ≡ i * Δ + i
  expand₁ = solve-∀

  expand₂ : ∀ Δ i e → (1ℚ - i * i) * (Δ * e) ≡ e * (Δ - i * (i * Δ))
  expand₂ = solve-∀

  expand₃ : ∀ Δ i e → e * ((Δ - 1ℚ) * (1ℚ + i)) ≡ (e * (Δ - 1ℚ)) * (1ℚ + i)
  expand₃ = solve-∀

  expand₄ : ∀ Δ i → (Δ - 1ℚ) * (1ℚ + i) ≡ (Δ - i) + (i * Δ - 1ℚ)
  expand₄ = solve-∀

  expand₅ : ∀ Δ i → (Δ - i) + (1ℚ - 1ℚ) ≡ Δ - i
  expand₅ = solve-∀

  *-identityʳ′ : ∀ i → i * 1ℚ ≡ i
  *-identityʳ′ = solve-∀

-- (Δ+1)/Δ = (1 − 1/Δ²)·Δ/(Δ−1), with i = 1/Δ and e = 1/(Δ−1) given as inverses.
swap-ratio : ∀ (Δ i e : ℚ) → i * Δ ≡ 1ℚ → e * (Δ - 1ℚ) ≡ 1ℚ →
  (Δ + 1ℚ) * i ≡ (1ℚ - i * i) * (Δ * e)
swap-ratio Δ i e hi he = sym (begin
  (1ℚ - i * i) * (Δ * e)       ≡⟨ expand₂ Δ i e ⟩
  e * (Δ - i * (i * Δ))        ≡⟨ cong (λ x → e * (Δ - i * x)) hi ⟩
  e * (Δ - i * 1ℚ)             ≡⟨ cong (λ x → e * (Δ - x)) (*-identityʳ′ i) ⟩
  e * (Δ - i)                  ≡⟨ cong (e *_) key ⟩
  e * ((Δ - 1ℚ) * (1ℚ + i))    ≡⟨ expand₃ Δ i e ⟩
  (e * (Δ - 1ℚ)) * (1ℚ + i)    ≡⟨ cong (_* (1ℚ + i)) he ⟩
  1ℚ * (1ℚ + i)                ≡⟨ *-identityˡ _ ⟩
  1ℚ + i                       ≡⟨ cong (_+ i) (sym hi) ⟩
  i * Δ + i                    ≡⟨ sym (expand₁ Δ i) ⟩
  (Δ + 1ℚ) * i                 ∎)
  where
    open ≡-Reasoning
    key : Δ - i ≡ (Δ - 1ℚ) * (1ℚ + i)
    key = sym (trans (expand₄ Δ i) (trans (cong (λ x → (Δ - i) + (x - 1ℚ)) hi) (expand₅ Δ i)))

-- The same identity with division.
swap-ratio-÷ : ∀ Δ .{{_ : NonZero Δ}} .{{_ : NonZero (Δ - 1ℚ)}} →
  (Δ + 1ℚ) ÷ Δ ≡ (1ℚ - (1/ Δ) * (1/ Δ)) * (Δ ÷ (Δ - 1ℚ))
swap-ratio-÷ Δ = swap-ratio Δ (1/ Δ) (1/ (Δ - 1ℚ)) (Q.*-inverseˡ Δ) (Q.*-inverseˡ (Δ - 1ℚ))

------------------------------------------------------------------------
-- The excluded values Δ = 0, 1, −1

0≢1 : ¬ (0ℚ ≡ 1ℚ)
0≢1 ()

no-inverse-at-0 : ∀ Δ i → Δ ≡ 0ℚ → ¬ (i * Δ ≡ 1ℚ)
no-inverse-at-0 Δ i refl h = 0≢1 (trans (sym (*-zeroʳ i)) h)

no-inverse-at-1 : ∀ Δ e → Δ ≡ 1ℚ → ¬ (e * (Δ - 1ℚ) ≡ 1ℚ)
no-inverse-at-1 Δ e refl h = 0≢1 (trans (sym (*-zeroʳ e)) h)

-- At Δ = −1 the ratio vanishes.
ratio-at-minus-1 : ∀ Δ i → Δ ≡ - 1ℚ → i * Δ ≡ 1ℚ → 1ℚ - i * i ≡ 0ℚ
ratio-at-minus-1 Δ i refl hi = trans (cong (λ x → 1ℚ - x * x) i≡-1) refl
  where
    neg-eq : ∀ i → i ≡ - (i * (- 1ℚ))
    neg-eq = solve-∀
    i≡-1 : i ≡ - 1ℚ
    i≡-1 = trans (neg-eq i) (cong -_ hi)
