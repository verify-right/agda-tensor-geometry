{-# OPTIONS --safe --without-K #-}
-- Coefficients of (1 - X)⁻³ = Σ C(s + 2, 2) Xˢ at zero and at infinity,
-- and the kernel laws at sample degrees, checked by computation.
module Arithmetic.FermionKernelExample where

open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _-_)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.FermionKernel

-- Degrees -2, …, 3.
window : List ℤ
window = -[1+ 1 ] ∷ -[1+ 0 ] ∷ + 0 ∷ + 1 ∷ + 2 ∷ + 3 ∷ []

-- At zero: 1, 3, 6, 10, … from degree 0; nothing below.
forward : map (F 3) window ≡ + 0 ∷ + 0 ∷ + 1 ∷ + 3 ∷ + 6 ∷ + 10 ∷ []
forward = refl

-- At infinity: -1, -3, -6, … from degree -3 downward; nothing above.
reverse : map (R 3) (-[1+ 4 ] ∷ -[1+ 3 ] ∷ -[1+ 2 ] ∷ window)
        ≡ -[1+ 5 ] ∷ -[1+ 2 ] ∷ -[1+ 0 ] ∷ + 0 ∷ + 0 ∷ + 0 ∷ + 0 ∷ + 0 ∷ + 0 ∷ []
reverse = refl

-- Three differences clear both poles of order two: Δ³ F₂ = Δ³ R₂ = Δ δ.
cleared-forward : map (iterate Δ (F 2) 3) window ≡ + 0 ∷ + 0 ∷ + 1 ∷ -[1+ 0 ] ∷ + 0 ∷ + 0 ∷ []
cleared-forward = refl

cleared-reverse : map (iterate Δ (R 2) 3) window ≡ + 0 ∷ + 0 ∷ + 1 ∷ -[1+ 0 ] ∷ + 0 ∷ + 0 ∷ []
cleared-reverse = refl

-- Two differences leave one of three poles; the expansions differ by 1 everywhere.
delta : map (λ s → iterate Δ (F 3) 2 s - iterate Δ (R 3) 2 s) window
      ≡ + 1 ∷ + 1 ∷ + 1 ∷ + 1 ∷ + 1 ∷ + 1 ∷ []
delta = refl
