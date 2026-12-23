{-# OPTIONS --safe --without-K #-}
-- Units modulo t^L over 𝔽₂ (`Algebra.JetUnit`).
--   u = 1 + t has the inverse 1 + t + t² modulo t³ (computed by `unit-mod`);
--   the pivot d = t + t² = t·(1 + t) has valuation 1, so T₃[d] is equivalent to T₃[t].
module Algebra.JetUnitExample where

open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; _∷_; []; tabulate)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; _≢_)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Polynomial.Base isField using (Poly; hd)
open import Algebra.JetToeplitzExample using (rows)
open import Algebra.JetToeplitz isField using (T)
open import Algebra.JetUnit isField _≟_ inverse nontrivial using (unit-mod; scalar)

u : Poly
u = i ∷ i ∷ []

1+t≢0 : hd u ≢ o
1+t≢0 ()

-- The inverse of 1 + t modulo t³ is 1 + t + t²; its jet matrix is the lower triangular Toeplitz matrix of ones.
inverse-jet : rows (T 3 (scalar (proj₁ (unit-mod 3 u 1+t≢0)))) ≡
  (i ∷ o ∷ o ∷ []) ∷ (i ∷ i ∷ o ∷ []) ∷ (i ∷ i ∷ i ∷ []) ∷ []
inverse-jet = refl
