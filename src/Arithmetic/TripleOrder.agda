{-# OPTIONS --safe --without-K #-}
-- Three pairwise distinct points are ordered by the lexicographic order of Arithmetic.LexOrder in one of six ways.
module Arithmetic.TripleOrder where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.LexOrder using (_<ˡ_; <ˡ-cmp)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

data Order3 (a b c : Point) : Set where
  o-abc : a <ˡ b → b <ˡ c → Order3 a b c
  o-acb : a <ˡ c → c <ˡ b → Order3 a b c
  o-cab : c <ˡ a → a <ˡ b → Order3 a b c
  o-bac : b <ˡ a → a <ˡ c → Order3 a b c
  o-bca : b <ˡ c → c <ˡ a → Order3 a b c
  o-cba : c <ˡ b → b <ˡ a → Order3 a b c

private
  Cmp : Point → Point → Set
  Cmp x y = x <ˡ y ⊎ (x ≡ y ⊎ y <ˡ x)

order3 : ∀ {a b c} → (a ≡ b → ⊥) → (b ≡ c → ⊥) → (a ≡ c → ⊥) → Order3 a b c
order3 {a} {b} {c} nab nbc nac = ab (<ˡ-cmp a b) (<ˡ-cmp b c) (<ˡ-cmp a c)
  where
  ab : Cmp a b → Cmp b c → Cmp a c → Order3 a b c
  ab (inj₂ (inj₁ e)) _ _ = ⊥-elim (nab e)
  ab (inj₁ x) (inj₁ y) _ = o-abc x y
  ab (inj₁ x) (inj₂ (inj₁ e)) _ = ⊥-elim (nbc e)
  ab (inj₁ x) (inj₂ (inj₂ y)) (inj₁ z) = o-acb z y
  ab (inj₁ x) (inj₂ (inj₂ y)) (inj₂ (inj₁ e)) = ⊥-elim (nac e)
  ab (inj₁ x) (inj₂ (inj₂ y)) (inj₂ (inj₂ z)) = o-cab z x
  ab (inj₂ (inj₂ x)) (inj₁ y) (inj₁ z) = o-bac x z
  ab (inj₂ (inj₂ x)) (inj₁ y) (inj₂ (inj₁ e)) = ⊥-elim (nac e)
  ab (inj₂ (inj₂ x)) (inj₁ y) (inj₂ (inj₂ z)) = o-bca y z
  ab (inj₂ (inj₂ x)) (inj₂ (inj₁ e)) _ = ⊥-elim (nbc e)
  ab (inj₂ (inj₂ x)) (inj₂ (inj₂ y)) _ = o-cba y x
