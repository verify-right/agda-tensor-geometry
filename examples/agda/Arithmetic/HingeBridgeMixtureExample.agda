{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.HingeBridgeMixture` for the profiles (4,0), (2,2) with weights
-- 1, 1 against g = (3,1). (2,2) does not dominate g at h = 2; the summed
-- hinges do at the six entries, hence at every integer.
module Arithmetic.HingeBridgeMixtureExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _≤_; _-_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable using (from-yes)
open import Arithmetic.HingeComparison using (pos)
open import Arithmetic.HingeFunctional using (Phi)
open import Arithmetic.HingeBridgeMixture

private
  g : ℕ → ℤ
  g 0 = + 3
  g _ = + 1

  lam : ℕ → ℕ → ℤ
  lam 0 0 = + 4
  lam 0 _ = + 0
  lam _ _ = + 2

  c : ℕ → ℤ
  c _ = + 1

  at? : ∀ h → Dec (HingeAt 2 2 c lam g h)
  at? h = _ ZP.≤? _

  check-g : ∀ j → j <ₙ 2 → HingeAt 2 2 c lam g (g j)
  check-g 0 _ = from-yes (at? (+ 3))
  check-g 1 _ = from-yes (at? (+ 1))
  check-g (suc (suc _)) (s≤s (s≤s ()))

  check-lam : ∀ p j → p <ₙ 2 → j <ₙ 2 → HingeAt 2 2 c lam g (lam p j)
  check-lam 0 0 _ _ = from-yes (at? (+ 4))
  check-lam 0 1 _ _ = from-yes (at? (+ 0))
  check-lam 1 0 _ _ = from-yes (at? (+ 2))
  check-lam 1 1 _ _ = from-yes (at? (+ 2))
  check-lam (suc (suc _)) _ (s≤s (s≤s ())) _
  check-lam _ (suc (suc _)) _ (s≤s (s≤s ()))

transferred : ∀ k ws → S 2 2 c lam g (Phi k ws) ≤ M 2 2 c lam g (Phi k ws)
transferred = mixture-transfer 2 2 c lam g check-g check-lam
