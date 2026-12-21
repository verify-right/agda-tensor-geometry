{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 7.8, p. 34.
-- https://hexagonmath.org/pdf/2612.04265v1#page=34
-- Each leg uses the same quotient and remainder as Tensor.Legwise.power.
-- The two equalities of opposite labels therefore split independently.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareAlphabet {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; zero; remQuot)
open import Data.Fin.Properties using (combine-remQuot)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Matrix.Base semiring using (Matrix; I)
open import Tensor.Finite R using (Tensor; _≈ᵗ_)
open import Tensor.Legwise using (module Ops)
open Ops R using (power)
open import Arithmetic.SquareStar semiring using (centre; I-diag)
open import Arithmetic.SquareWireDelta semiring using (I-combine)

square : ∀ {q} → Matrix q q → Tensor (q ∷ q ∷ q ∷ q ∷ [])
square C (a , a′ , b , b′ , tt) = centre C a a′ b b′

module Split (q r : ℕ) where
  hi : Fin (q · r) → Fin q
  hi i = proj₁ (remQuot {q} r i)

  lo : Fin (q · r) → Fin r
  lo i = proj₂ (remQuot {q} r i)

  delta : ∀ i j → I i j ≈ I (hi i) (hi j) * I (lo i) (lo j)
  delta i j = trans (reflexive (E.cong₂ I
    (E.sym (combine-remQuot {q} r i)) (E.sym (combine-remQuot {q} r j))))
    (I-combine (hi i) (hi j) (lo i) (lo j))

  product : Matrix q q → Matrix r r → Matrix (q · r) (q · r)
  product C D i j = C (hi i) (hi j) * D (lo i) (lo j)

  factor : ∀ C D a a′ b b′ → centre (product C D) a a′ b b′ ≈
    centre C (hi a) (hi a′) (hi b) (hi b′) *
    centre D (lo a) (lo a′) (lo b) (lo b′)
  factor C D a a′ b b′ = trans
    (*-cong (delta a a′) (trans (*-cong (delta b b′) refl) (medial _ _ _ _)))
    (medial _ _ _ _)

weights : ∀ {q} → Matrix q q → ∀ k → Matrix (q ^ k) (q ^ k)
weights C zero _ _ = 1#
weights {q} C (suc k) = Split.product q (q ^ k) C (weights C k)

square-power : ∀ {q} (C : Matrix q q) k → square (weights C k) ≈ᵗ power (square C) k
square-power C zero (zero , zero , zero , zero , tt) =
  trans (*-cong (I-diag {1} zero) (trans (*-cong (I-diag {1} zero) refl) (*-identityˡ _))) (*-identityˡ _)
square-power {q} C (suc k) (a , a′ , b , b′ , tt) =
  trans (factor C (weights C k) a a′ b b′)
    (*-cong refl (square-power C k (lo a , lo a′ , lo b , lo b′ , tt)))
  where open Split q (q ^ k)

-- A supplied entrywise inverse propagates even over rings with zero divisors.
units : ∀ {q} (C D : Matrix q q) → (∀ i j → C i j * D i j ≈ 1#) →
  ∀ k i j → weights C k i j * weights D k i j ≈ 1#
units C D inv zero i j = *-identityˡ _
units {q} C D inv (suc k) i j = trans (medial _ _ _ _)
  (trans (*-cong (inv (hi i) (hi j)) (units C D inv k (lo i) (lo j))) (*-identityˡ _))
  where open Split q (q ^ k)
