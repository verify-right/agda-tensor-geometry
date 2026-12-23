{-# OPTIONS --safe --without-K #-}
-- Examples for `Matrix.MaximalRankCompressionField` over 𝔽₂, where the hypothesis |K| ≥ r+2 holds for r = 0 only.
--  * r = 0, B = [[b]]: if the 1×1 minors τ·b of 0 + τB vanish at the two nodes 0, 1 of 𝔽₂, then b = 0 (`uses`).
--  * the zero matrix satisfies the hypothesis, and `compress` gives a factorization of B with empty inner size.
--  * for r = 2 the hypothesis fails over 𝔽₂: `Matrix.MaximalRankCompressionExample.F2.evaluate-fails`.
module Matrix.MaximalRankCompressionFieldExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Matrix.MaximalRankCompressionField isField _≟_ inverse nontrivial
open import Matrix.BorderedMinor isField _≟_ inverse nontrivial using (sep-of-distinct)
open import Algebra.Polynomial.Base isField using (Ring)
open import Matrix.Base (CommutativeRing.semiring Ring) using () renaming (Matrix to KMatrix)
open import Matrix.SparseFactor Ring using (SF)

nodes : List F
nodes = o ∷ i ∷ []

distinct : AllPairs _≢_ nodes
distinct = ((λ ()) ∷ []) ∷ [] ∷ []

const1 : F → KMatrix (0 Data.Nat.Base.+ 1) (0 Data.Nat.Base.+ 1)
const1 b _ _ = b

-- Vanishing of the 1×1 minors at the nodes 0 and 1 forces b = 0.
uses : ∀ b → Vanishes {0} {1} {1} (const1 b) nodes → b ≡ o
uses b van = B22-zero {0} {1} {1} (const1 b) nodes (sep-of-distinct distinct) refl van zero zero

-- The zero matrix satisfies the hypothesis; `compress` factors it with inner size 0 + 0.
zero-van : Vanishes {0} {1} {1} (const1 o) nodes
zero-van zero zero = refl ∷ refl ∷ []

zero-compress : SF (0 Data.Nat.Base.+ 0) 0 (const1 o)
zero-compress = compress {0} {1} {1} (const1 o) nodes (sep-of-distinct distinct) refl zero-van
