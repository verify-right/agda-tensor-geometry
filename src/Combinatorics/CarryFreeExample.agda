{-# OPTIONS --safe --without-K #-}
-- Carry-free encoding with H = 3 (base 6): values of digit pairs and a progression x + z = 2y.
module Combinatorics.CarryFreeExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.CarryFree 2

-- Remainders (0,1), (1,1), (2,1) with leading bits (1,0): a progression in every digit.
x y z : Pts 2
x = (true , fz)      , (false , fs fz) , tt
y = (true , fs fz)   , (false , fs fz) , tt
z = (true , fs (fs fz)) , (false , fs fz) , tt

values : (val x ≡ 9) × (val y ≡ 10) × (val z ≡ 11)
values = refl , refl , refl

-- The numbers form a progression: x + z = 2y; the theorem gives this digit by digit.
ap : val x + val z ≡ 2 * val y
ap = refl

digitwise : ∀ i → rs x i + rs z i ≡ 2 * rs y i
digitwise = carry-free 2 x z y (refl , refl , tt) (refl , refl , tt) ap
