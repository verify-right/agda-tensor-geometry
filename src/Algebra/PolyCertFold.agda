{-# OPTIONS --safe --without-K #-}
-- Eliminate cone syntax while the coefficient ring is abstract. In
-- particular the target interpretation may live in a larger universe.
module Algebra.PolyCertFold where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.PolyCertCone
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Level using (_⊔_)

module _ {c ℓ p} (K : CommutativeRing c ℓ) {I : Set} (x : I → CommutativeRing.Carrier K)
         (P : CommutativeRing.Carrier K → ℕ → Set p) where
  open CommutativeRing K
  private
    nat = natCast commutativeSemiring

  module _ (lit : ∀ k → P (nat k) k) (var : ∀ i → P (x i) 1)
           (plus : ∀ {a b i j} → P a i → P b j → P (a + b) (i +ₙ j))
           (times : ∀ {a b i j} → P a i → P b j → P (a * b) (i *ₙ j))
           (change : ∀ {a b i} → a ≈ b → P a i → P b i) where
    fold-nn : ∀ {a i} → Nn K x a i → P a i
    fold-nn (nn-nat k) = lit k
    fold-nn (nn-var i) = var i
    fold-nn (nn-add a b) = plus (fold-nn a) (fold-nn b)
    fold-nn (nn-mul a b) = times (fold-nn a) (fold-nn b)
    fold-nn (nn-resp e a) = change e (fold-nn a)

  module _ {q} (Q : Carrier → Set q) {Γ : Carrier → Set (c ⊔ ℓ)}
           (coeff : ∀ {a i} → Nn K x a i → P a i)
           (prem : ∀ {a} → Γ a → Q a) (unit : Q 1#)
           (plus : ∀ {a b} → Q a → Q b → Q (a + b))
           (times : ∀ {a b i} → P a i → Q b → Q (a * b))
           (change : ∀ {a b} → a ≈ b → Q a → Q b) where
    fold-cone : ∀ {a} → Cone K x Γ a → Q a
    fold-cone (row r) = prem r
    fold-cone one = unit
    fold-cone (add a b) = plus (fold-cone a) (fold-cone b)
    fold-cone (mulN n b) = times (coeff n) (fold-cone b)
    fold-cone (resp e a) = change e (fold-cone a)
