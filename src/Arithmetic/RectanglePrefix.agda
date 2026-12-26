{-# OPTIONS --safe --without-K #-}
-- The prefix identity for standard tableaux of a rectangle, in terms of complements.
--
-- Cut a standard tableau of the rectangle k^a after its first m entries.  The entries 1, …, m form a tableau of some shape
-- μ ⊆ k^a with m boxes; the others form a skew tableau of shape k^a/μ, which the half turn makes a tableau of shape μ^c.  Hence
--
--   #SYT(k^a)  =  Σ_{μ ⊆ k^a, |μ| = m}  #SYT(μ) · #SYT(μ^c)           for m ≤ a·k        (`prefix-complement`).
--
-- It follows from `Arithmetic.PathCutting.prefix-rect` and `Arithmetic.SkewRotation.skew-rect`.
-- `skew-complement-law` is `Arithmetic.PrefixLaw.complement-law` with #SYT(k^a/ν) in place of #SYT(ν^c):
--
--   |ν^c|! · (#SYT(ν) · Π b_i!)  =  |ν|! · (#SYT(k^a/ν) · Π b_i'!),
--
-- where b_i = ν_i + (a − i) and b_i' are the shifted parts of ν and ν^c.
--
-- `skew-rect` needs μ ⊆ k^a, so the sums are compared by `sumVec-cong-inside` and `sumParts-cong-inside`, which ask for equality
-- of the terms only inside the rectangle.
--
-- Source: H. Chen and Y. Yuan, arXiv:2611.28474v2, Proposition 5.2.  Formula (5.8) there says that the shape of the first m
-- entries of a uniform tableau of shape k^a is μ with probability #SYT(μ)·#SYT(μ^c)/#SYT(k^a).  `prefix-complement` is the
-- statement that these probabilities have sum 1, with the denominator cleared; no probability space is defined here.
-- See also: R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999, §7.10.

module Arithmetic.RectanglePrefix where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _!)
import Data.Nat.Properties as ℕₚ
open import Data.Fin.Base using (toℕ)
import Data.Fin.Properties as Finₚ
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using ([]; _∷_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Arithmetic.YoungDiagram
open import Arithmetic.SkewTableaux using (cntSkew)
open import Arithmetic.PartitionSum using (sumVec; slice; ∑≗)
open import Arithmetic.PathCutting using (decr?; wtd; wtd-aux; sumParts; cnt-vanish; prefix-rect)
open import Arithmetic.PrefixLaw using (Inside; complement; complement-size; complement-law)
open import Arithmetic.AitkenRecursion using (Fb)
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.SkewRotation using (skew-rect)

------------------------------------------------------------------------
-- Sums of functions that agree inside the rectangle

sumVec-cong-inside : ∀ a k {G H : Vec ℕ a → ℕ} → (∀ v → Inside k v → G v ≡ H v) → sumVec a k G ≡ sumVec a k H
sumVec-cong-inside zero    k e = e [] []
sumVec-cong-inside (suc a) k {G} {H} e = ∑≗ (slice a k G) (slice a k H)
  (λ y → sumVec-cong-inside a k (λ v ins → e (toℕ y ∷ v) (Finₚ.toℕ≤pred[n] y ∷ ins)))

sumParts-cong-inside : ∀ a k {F G : Partition a → ℕ} → (∀ μ → Inside k (rows μ) → F μ ≡ G μ) →
  sumParts a k F ≡ sumParts a k G
sumParts-cong-inside a k {F} {G} e = sumVec-cong-inside a k {wtd F} {wtd G} (λ v ins → go v ins (decr? v))
  where
    go : ∀ v → Inside k v → (d : Dec (Decreasing v)) → wtd-aux F v d ≡ wtd-aux G v d
    go v ins (yes d) = e (v , d) ins
    go v ins (no _)  = refl

------------------------------------------------------------------------
-- The prefix identity

-- #SYT(k^a) = Σ_{μ ⊆ k^a} [|μ| = m] · (#SYT(μ) · #SYT(μ^c)),  m + n = a·k
prefix-complement : ∀ a k m n → m + n ≡ a * k →
  #SYT (rect a k) ≡ sumParts a k (λ μ → one-if (size (rows μ) ℕₚ.≟ m) * (#SYT μ * #SYT (complement k μ)))
prefix-complement a k m n mn =
  trans (prefix-rect a k n m (trans (ℕₚ.+-comm n m) mn))
        (sumParts-cong-inside a k (λ μ ins → term μ ins (size (rows μ) ℕₚ.≟ m)))
  where
    term : ∀ μ → Inside k (rows μ) → (d : Dec (size (rows μ) ≡ m)) →
      cnt m μ * cntSkew n μ (rect a k) ≡ one-if d * (#SYT μ * #SYT (complement k μ))
    term μ ins (yes s) =
      trans (cong₂ _*_ (cong (λ i → cnt i μ) (sym s))
                       (trans (skew-rect n k μ ins) (cong (λ i → cnt i (complement k μ)) (sym size-c))))
            (sym (ℕₚ.*-identityˡ _))
      where
        size-c : size (rows (complement k μ)) ≡ n
        size-c = ℕₚ.+-cancelˡ-≡ m _ _
          (trans (cong (_+ size (rows (complement k μ))) (sym s)) (trans (complement-size k μ ins) (sym mn)))
    term μ ins (no ¬s) = cong (_* cntSkew n μ (rect a k)) (cnt-vanish m μ ¬s)

------------------------------------------------------------------------
-- The complement law for the skew shape k^a/ν

skew-complement-law : ∀ {a} k (ν : Partition a) → Inside k (rows ν) →
  (size (rows (complement k ν)) !) * (#SYT ν * Fb (rows ν))
    ≡ (size (rows ν) !) * (cntSkew (size (rows (complement k ν))) ν (rect a k) * Fb (rows (complement k ν)))
skew-complement-law k ν ins =
  trans (complement-law k ν ins)
        (cong (λ c → (size (rows ν) !) * (c * Fb (rows (complement k ν))))
              (sym (skew-rect (size (rows (complement k ν))) k ν ins)))
