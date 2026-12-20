{-# OPTIONS --safe --without-K #-}

-- Pointwise mismatch for fermionic occupation words.
--
-- A fermionic state of n modes is a word `State n = Vec Bool n`
-- (Arithmetic.FermionBasis). Two distinct words must disagree at some
-- mode: this is the constructive contrapositive of extensionality for
-- `Vec`, i.e. of injectivity of `lookup xs`. We specialise the result
-- to fixed-degree basis labels using `FermionBasis.unique`, which
-- already proves that `decode` is injective on `Basis n k`.
module Arithmetic.WordMismatch where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂)

open import Arithmetic.FermionBasis using (State; Basis; decode; unique)

-- Two distinct words of length n differ at some position.
mismatch : ∀ {n} (x y : State n) → x ≢ y → Σ (Fin n) (λ i → lookup x i ≢ lookup y i)
mismatch [] [] x≢y with x≢y refl
... | ()
mismatch (a ∷ as) (b ∷ bs) x≢y with a ≟ b
... | no  a≢b = zero , a≢b
... | yes refl = step
  where
  as≢bs : as ≢ bs
  as≢bs as≡bs = x≢y (cong (a ∷_) as≡bs)

  step : Σ (Fin (suc _)) (λ i → lookup (a ∷ as) i ≢ lookup (a ∷ bs) i)
  step with mismatch as bs as≢bs
  ... | i , p = suc i , p

-- Specialisation: distinct fixed-degree basis labels decode to words
-- that disagree at some mode. Contrapositive of `FermionBasis.unique`
-- supplies the premise `decode i ≢ decode j` that `mismatch` consumes.
labelMismatch : ∀ {n k} (i j : Basis n k) → i ≢ j →
                Σ (Fin n) (λ p → lookup (decode {n} {k} i) p ≢ lookup (decode {n} {k} j) p)
labelMismatch i j i≢j = mismatch (decode i) (decode j) decode-i≢decode-j
  where
  decode-i≢decode-j : decode i ≢ decode j
  decode-i≢decode-j di≡dj = i≢j (unique i j di≡dj)
