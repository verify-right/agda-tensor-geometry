{-# OPTIONS --safe --without-K #-}
-- The circle as the boundary of a triangle: its faces, incidence matrix and homology torsion formula.
module Arithmetic.RelativeSimplicialHomologyExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; _⊆_; ∣_∣; ⊥)
open import Data.Fin.Subset.Properties using (_⊆?_; ∣⊥∣≡0; p⊆q⇒∣p∣≤∣q∣)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base using (ℕ; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.SubsetComplex using (Complex)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.TorsionDeterminantalDivisor using (minors-gcd)
open import Group.Torsion using (TorsionOrder)
open import Arithmetic.RelativeSimplicialHomology

-- All faces of the triangle with at most two vertices.
circle : Complex 3
circle = record
  { mem = λ U → ∣ U ∣ ≤ 2
  ; empty = z≤n
  ; down = λ i c → NP.≤-trans (p⊆q⇒∣p∣≤∣q∣ i) c }

open Pair circle (point-free 3) (λ U → ∣ U ∣ NP.≤? 2) (λ U → U ⊆? ⊥)

three-vertices : cells 1 ≡ 3
three-vertices = refl

three-edges : cells 2 ≡ 3
three-edges = refl

-- The first edge is {1,2}; its boundary is {2} − {1}.
first-edge : face 2 zero ≡ false ∷ true ∷ true ∷ []
first-edge = refl

first-column : boundary 1 zero zero ≡ + 1 × boundary 1 (suc zero) zero ≡ -[1+ 0 ] × boundary 1 (suc (suc zero)) zero ≡ + 0
first-column = refl , refl , refl

-- Tor H₀ is counted by the minors of the vertex–edge matrix.
H₀-torsion : ∃ λ r → Rank (λ a b → ι (boundary 1 a b)) r × TorsionOrder (H 0) (minors-gcd (boundary 1) r)
H₀-torsion = relative-torsion 0
