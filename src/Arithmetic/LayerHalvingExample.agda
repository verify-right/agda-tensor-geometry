{-# OPTIONS --safe --without-K #-}
module Arithmetic.LayerHalvingExample where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (_∷_; [])
open import Data.Bool.Base using (Bool; true; false; not; _∨_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LayerSystem using (Seq; Convex; convex?)
open import Arithmetic.CubeMultilinear using (weight)
open import Arithmetic.LayerHalving

-- Two constant terms {∅} on {0,1}: rank 0, length t = 2, w = 1.
M : Seq 2
M _ (a ∷ b ∷ []) = not (a ∨ b)

cv : Convex 2 M
cv = toWitness {a? = convex? 2 M} tt

rk : Rank≤ 0 2 M
rk m _ (false ∷ false ∷ []) _ = z≤n
rk m _ (false ∷ true ∷ [])  ()
rk m _ (true ∷ b ∷ [])      ()

nv : NonVoid 2 M
nv _ _ = refl

-- (2·0+2)·1 ≤ 2: a minor of length ≥ 1 with support of at most 2/2 elements.
H : Halved 0 1 2 M
H = halving-core 0 1 2 M cv rk nv (s≤s z≤n) (s≤s (s≤s z≤n))

_ = small H
_ = links H
