{-# OPTIONS --safe --without-K #-}
-- Arithmetic.SubsetComplexRank on three vertices: the full simplex, the
-- boundary of the triangle and a path, each with its rank and support.
module Arithmetic.SubsetComplexRankExample where

open import Arithmetic.SubsetComplex
open import Arithmetic.SubsetComplexRank
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; outside; ⊤; ∣_∣)
open import Data.Fin.Subset.Properties using (⊆⊤; ⊆-refl)
import Data.Vec.Base
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
import Data.List.Relation.Unary.Any as Any
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

e01 e02 e12 : Subset 3
e01 = inside ∷ inside ∷ outside ∷ []
e02 = inside ∷ outside ∷ inside ∷ []
e12 = outside ∷ inside ∷ inside ∷ []

-- full simplex on three vertices: rank 3
full : Complex 3
full = Vert ⊤

full-rank : Rank full 3
full-rank = Rank-simplex

-- boundary of the triangle: three edges, rank 2
triangle : Complex 3
triangle = generated e01 (e02 ∷ e12 ∷ [])

edges-≤2 : All (λ G → ∣ G ∣ ≤ 2) (e01 ∷ e02 ∷ e12 ∷ [])
edges-≤2 = s≤s (s≤s z≤n) ∷ s≤s (s≤s z≤n) ∷ s≤s (s≤s z≤n) ∷ []

triangle-rank : Rank triangle 2
triangle-rank = Rank-generated e01 (e02 ∷ e12 ∷ []) edges-≤2 (Any.here refl)

-- the boundary is a subcomplex of the full simplex, so 2 ≤ 3
triangle-⊑-full : triangle ⊑ full
triangle-⊑-full _ = ⊆⊤

-- path 0 - 1 - 2: rank 2, and vertex 2 is in the support
path : Complex 3
path = generated e01 (e12 ∷ [])

path-rank : Rank path 2
path-rank = Rank-generated e01 (e12 ∷ []) (s≤s (s≤s z≤n) ∷ s≤s (s≤s z≤n) ∷ []) (Any.here refl)

path-⊑-triangle : path ⊑ triangle
path-⊑-triangle (Any.here h) = Any.here h
path-⊑-triangle (Any.there (Any.here h)) = Any.there (Any.there (Any.here h))

rank-path≤triangle : 2 ≤ 2
rank-path≤triangle = Rank-⊑ {K = path} {L = triangle} path-⊑-triangle path-rank triangle-rank

rank-triangle≤full : 2 ≤ 3
rank-triangle≤full = Rank-⊑ {K = triangle} {L = full} triangle-⊑-full triangle-rank full-rank

-- vertex 2 lies in the support of the path, via the edge {1,2}
path-supp-2 : Supp path (suc (suc zero))
path-supp-2 = ∃⇒Supp {K = path} {U = e12} (Any.there (Any.here ⊆-refl)) (Data.Vec.Base.there (Data.Vec.Base.there Data.Vec.Base.here))
