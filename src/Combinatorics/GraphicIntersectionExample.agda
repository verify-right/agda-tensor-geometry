{-# OPTIONS --safe --without-K #-}
-- Ground set {0,1,2}: A is the path 0-1-2-3, B is the star at 0 on 4 vertices.
-- I = S is common independent (a spanning tree of both), so |I| = 3 ≤ rk A_J + rk B_{S∖J}
-- for every choice of J.
module Combinatorics.GraphicIntersectionExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n; _+_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Product.Base using (_,_; _×_)
open import Data.Bool.Base using (Bool; true; false; not)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ea eb : Fin 3 → Fin 4 × Fin 4
ea fz = fz , fs fz
ea (fs fz) = fs fz , fs (fs fz)
ea (fs (fs fz)) = fs (fs fz) , fs (fs (fs fz))
eb k = fz , fs k

open import Combinatorics.GraphicRank 4
open import Combinatorics.GraphicIntersection 4 ea eb

S : List (Fin 3)
S = fz ∷ fs fz ∷ fs (fs fz) ∷ []

-- J = {0}
p : Fin 3 → Bool
p fz = true
p (fs _) = false

q : Fin 3 → Bool
q k = not (p k)

rank-A : rank (map ea (part p S)) ≡ 1
rank-A = refl

rank-B : rank (map eb (part q S)) ≡ 2
rank-B = refl

S-common : Common S
S-common = cons _ _ (cons _ _ (cons _ _ nil (λ ())) (λ ())) (λ ())
         , cons _ _ (cons _ _ (cons _ _ nil (λ ())) (λ ())) (λ ())

bound : length S ≤ rank (map ea (part p S)) + rank (map eb (part q S))
bound = common-≤ p S S (λ m → m) S-common
