{-# OPTIONS --safe --without-K #-}
-- Round trip of Arithmetic.WordClassification for d = e = 1 over ℕ.
-- Fin ((1 + 1) ^ 1) = Fin 2: coordinate 0 has word [true], coordinate 1 has
-- word [false]; every block index lives in Fin 1.
module Arithmetic.WordClassificationExample where

open import Data.Nat.Base using (ℕ; _^_) renaming (_*_ to _*ₙ_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Arithmetic.WordCoordinates using (ones; zeros)
open import Arithmetic.GroupedWordProjection +-*-commutativeSemiring using (emb; wordLeg; emb-word)
open import Arithmetic.WordClassification +-*-commutativeSemiring using (blockOf; emb-retract; emb-section)

-- n = 0: one coordinate, empty word.
word₀ : wordLeg {1} {1} 0 zero ≡ []
word₀ = refl

block₀ : blockOf {1} {1} 0 zero ≡ zero
block₀ = refl

emb₀ : emb {1} {1} [] zero ≡ zero
emb₀ = refl

-- n = 1, word [true].
word-t : wordLeg {1} {1} 1 zero ≡ true ∷ []
word-t = refl

block-t : blockOf {1} {1} 1 zero ≡ zero
block-t = refl

emb-t : emb {1} {1} (true ∷ []) zero ≡ zero
emb-t = refl

-- n = 1, word [false].
word-f : wordLeg {1} {1} 1 (suc zero) ≡ false ∷ []
word-f = refl

block-f : blockOf {1} {1} 1 (suc zero) ≡ zero
block-f = refl

emb-f : emb {1} {1} (false ∷ []) zero ≡ suc zero
emb-f = refl

-- The general retraction specialises to the same equations.
retract-f : emb {1} {1} (false ∷ []) zero ≡ suc zero
retract-f = emb-retract {1} {1} 1 (suc zero)

retract-t : emb {1} {1} (true ∷ []) zero ≡ zero
retract-t = emb-retract {1} {1} 1 zero

-- n = 0: the retraction proof is the identity proof.
retract₀ : emb-retract {1} {1} 0 zero ≡ refl
retract₀ = refl

-- Section at both words of length 1. Each block index is the only point of Fin 1.
section-t :
  subst (λ w → Fin (1 ^ ones w *ₙ 1 ^ zeros w))
        (emb-word {1} {1} (true ∷ []) zero)
        (blockOf {1} {1} 1 (emb {1} {1} (true ∷ []) zero))
  ≡ zero
section-t = emb-section {1} {1} (true ∷ []) zero

section-f :
  subst (λ w → Fin (1 ^ ones w *ₙ 1 ^ zeros w))
        (emb-word {1} {1} (false ∷ []) zero)
        (blockOf {1} {1} 1 (emb {1} {1} (false ∷ []) zero))
  ≡ zero
section-f = emb-section {1} {1} (false ∷ []) zero
