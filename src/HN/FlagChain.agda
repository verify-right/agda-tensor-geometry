{-# OPTIONS --safe --without-K #-}
-- The chain of an HN series is a strict chain, hence already in canonical form.
--
-- Each step of `HN.Series.HNFrom` is semistable, and semistability includes a ≤ m and val a < val m.
-- So a, m₁, …, m_k (the base followed by the breakpoints) is a `StrictChain` (`flag-strict`), and
-- `HN.ChainNormalForm.normalize` fixes it (`flag-canonical`): no rank-0 piece occurs in a Harder–Narasimhan flag.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.FlagChain {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.List.Base using (_∷_)
open import Data.Integer.Base using (ℤ; _+_) renaming (_≤_ to _≤ᶻ_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Series L as Ser
import HN.ChainNormalForm L as CN

module Core (V : Valuation) (strict : Strict V)
            (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y) (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Ser.Core V strict D D-cong D-super
  open CN.Core V

  flag-strict : ∀ {p q a b} (h : HNFrom p q a b) → StrictChain (a ∷ breakpoints h)
  flag-strict (nilF _) = one _
  flag-strict (stepF sem _ _ rest) = step (proj₁ (proj₁ sem)) (proj₂ (proj₁ sem)) (flag-strict rest)

  flag-canonical : ∀ {p q a b} (h : HNFrom p q a b) → normalize (a ∷ breakpoints h) ≡ a ∷ breakpoints h
  flag-canonical h = normalize-id (flag-strict h)
