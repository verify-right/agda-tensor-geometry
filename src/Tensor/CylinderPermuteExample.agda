{-# OPTIONS --safe --without-K #-}
-- Swapping blocks 0 and 1 of the F₂ certificate for x₀x₁x₂ gives a one-term certificate for x₁x₀x₂ (same term count).
module Tensor.CylinderPermuteExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Permutation using (transpose)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using ([]; _∷_; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Modular.Ring as M
open M 0 using (commutativeRing)
open import Tensor.Cylinder commutativeRing
open import Tensor.CylinderPermute commutativeRing
open import Tensor.CylinderExample using (cert; f; bit)

swap01 = transpose {3} fz (fs fz)

cert′ = block-permute {B = Bool} swap01 cert

_ : length (terms cert′) ≡ 1
_ = length-block-permute swap01 cert

-- The permuted function at (1,0,1) is f (1,0,1) after exchanging the first two coordinates.
_ : (λ (x : Fin 3 → Bool) → f (permPt swap01 x)) (λ { fz → true ; (fs fz) → false ; (fs (fs fz)) → true }) ≡ 0
_ = refl
