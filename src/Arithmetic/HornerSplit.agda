{-# OPTIONS --safe --without-K #-}
-- Evaluating a coefficient vector in two parts: `Algebra.AffineMonoid.horner-++` for `DividedDifference.evalV`.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.HornerSplit {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Algebra.AffineMonoid semiring using (horner-++)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Arithmetic.DividedDifference R using (evalV)
open import Data.Vec.Base using (Vec; _++_)

evalV-++ : ∀ {m n} (cs : Vec Carrier m) (ds : Vec Carrier n) y → evalV (cs ++ ds) y ≈ evalV cs y + y ^ m * evalV ds y
evalV-++ cs ds y = horner-++ {y} {λ cs → evalV cs y} refl (λ _ _ → refl) cs ds
