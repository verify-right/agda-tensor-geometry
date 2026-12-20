{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; pred)
module Arithmetic.FermionCrossing {c ℓ} (R : CommutativeRing c ℓ) (n k : ℕ) where

open CommutativeRing R hiding (zero)
open import Arithmetic.Crossing commutativeSemiring using (Cut; cut; Works)
open import Arithmetic.FermionBasis
open import Arithmetic.FermionOperators R using (act; mixed)
open import Arithmetic.FermionResolution R using (probe; resolve; entry)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_)
open import Matrix.Base semiring using (sum-cong-≋)
import Relation.Binary.PropositionalEquality as E

private
  state : Basis n k → State n
  state = decode {n} {k}

upper : Cut n (choose n k) (choose n (suc k))
upper = cut (λ i y t → act true i (probe (suc k) t) (state y))
            (λ j z t → act false j (probe k z) (decode {n} {suc k} t))

lower : Cut n (choose n k) (choose n (pred k))
lower = cut (λ i z t → act true i (probe k z) (decode {n} {pred k} t))
            (λ j y t → act false j (probe (pred k) t) (state y))

-- At k = 0 the lower channel is a padded, identically zero term.
crossing : Works upper lower
crossing ((i , j) , y , z) = sym (trans (+-cong up down)
  (trans (mixed i j (probe k z) (state y)) (*-cong refl (entry {n} {k} y z))))
  where
  up = resolve true i (state y) (suc k) (E.cong suc (weight {n} {k} y)) (act false j (probe k z))
  down = trans (sum-cong-≋ {choose n (pred k)} (λ t → *-comm
    (act true i (probe k z) (decode {n} {pred k} t))
    (act false j (probe (pred k) t) (state y))))
    (resolve false j (state y) (pred k) (E.cong pred (weight {n} {k} y)) (act true i (probe k z)))
