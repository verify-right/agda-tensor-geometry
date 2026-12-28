{-# OPTIONS --safe --without-K #-}

-- Strict dominance of tabloids is well founded.
--
-- s ◁ t compares the counts #{ x ≤ i : t x ≤ r } for all r and i.  The sum of all counts is a
-- natural number (`rank`).  If s ◁ t then every count of s is at most that of t, and not
-- conversely, so rank s < rank t (`rank-strict`).
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978), §3.

module Arithmetic.TabloidDominanceWellFounded where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_; z≤n)
import Data.Nat.Induction as ℕI
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_)
open import Induction.WellFounded using (WellFounded)
import Induction.WellFounded as WF
import Relation.Binary.Construct.On as On

open import Arithmetic.TabloidDominance using (Tabloid; count; count≤; dominated; _◁_)

private
  module N = Sum ℕP.+-0-commutativeMonoid

  sum-mono : ∀ {n} (f g : Fin n → ℕ) → (∀ i → f i ≤ g i) → N.sum f ≤ N.sum g
  sum-mono {ℕ.zero}  f g h = z≤n
  sum-mono {ℕ.suc _} f g h = ℕP.+-mono-≤ (h zero) (sum-mono (f ∘ suc) (g ∘ suc) (h ∘ suc))

  -- f ≤ g with Σ g ≤ Σ f forces g ≤ f
  sum-rigid : ∀ {n} (f g : Fin n → ℕ) → (∀ i → f i ≤ g i) → N.sum g ≤ N.sum f → ∀ i → g i ≤ f i
  sum-rigid f g h le zero    = ℕP.+-cancelʳ-≤ (N.sum (g ∘ suc)) (g zero) (f zero)
    (ℕP.≤-trans le (ℕP.+-monoʳ-≤ (f zero) (sum-mono (f ∘ suc) (g ∘ suc) (h ∘ suc))))
  sum-rigid f g h le (suc i) = sum-rigid (f ∘ suc) (g ∘ suc) (h ∘ suc)
    (ℕP.+-cancelˡ-≤ (g zero) (N.sum (g ∘ suc)) (N.sum (f ∘ suc))
      (ℕP.≤-trans le (ℕP.+-monoˡ-≤ (N.sum (f ∘ suc)) (h zero)))) i

module _ {ℓ n : ℕ} where

  private
    -- the counts for one row index
    rowRank : Tabloid ℓ n → Fin ℓ → ℕ
    rowRank t r = N.sum (count t r)

  -- the sum of all counts
  rank : Tabloid ℓ n → ℕ
  rank t = N.sum (rowRank t)

  rank-strict : ∀ {s t : Tabloid ℓ n} → s ◁ t → rank s < rank t
  rank-strict {s} {t} (st , nts) = ℕP.≰⇒> λ le → nts (dominated λ r →
    sum-rigid (count s r) (count t r) (count≤ st r) (sum-rigid (rowRank s) (rowRank t) rows le r))
    where
    rows : ∀ r → rowRank s r ≤ rowRank t r
    rows r = sum-mono (count s r) (count t r) (count≤ st r)

  ◁-wellFounded : WellFounded (_◁_ {ℓ} {n})
  ◁-wellFounded = WF.Subrelation.wellFounded rank-strict (On.wellFounded rank ℕI.<-wellFounded)
