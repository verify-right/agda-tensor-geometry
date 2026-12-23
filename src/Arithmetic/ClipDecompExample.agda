{-# OPTIONS --safe --without-K #-}
-- Triangle (2,0), (0,1), (0,−1) cut by x ≥ 1, in direction u = (1,0) and
-- starting at its maximal vertex (2,0). The edge (−2,1) leaves the half-plane
-- at t = 1/2 and the edge (2,1) enters it at s = 1/2.
module Arithmetic.ClipDecompExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipExit using (Walk)
open import Arithmetic.ClipWalk using (walk-total)
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (dot)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _≤_; _*_; _+_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary.Decidable using (toWitness)

open import Data.Nat.Base using (ℕ)

n m : ℕ → ℚ
n k = (+ k) / 1
m k = -[1+ k ] / 1

u : ℚ × ℚ
u = n 1 , 0ℚ

D U : List (ℚ × ℚ)
D = (m 1 , n 1) ∷ (0ℚ , m 1) ∷ []
U = (n 2 , n 1) ∷ []

p₀ : ℚ × ℚ
p₀ = n 2 , 0ℚ

W : Walk p₀ (D ++ U) p₀
W = walk-total p₀ (D ++ U)

fall : All (λ e → dot u e ≤ 0ℚ) D
fall = toWitness {a? = _ Q.≤? _} tt ∷ toWitness {a? = _ Q.≤? _} tt ∷ []

rise : All (λ e → 0ℚ ≤ dot u e) U
rise = toWitness {a? = _ Q.≤? _} tt ∷ []

cases : ClipCases u (n 1) p₀ D U
cases = clip-cases u (n 1) p₀ D U W fall rise

exit-t entry-s : ∀ {u c p D U} → ClipCases u c p D U → ℚ
exit-t (cut _ X) = Cut.t X
exit-t _ = 0ℚ
entry-s (cut _ X) = Cut.s X
entry-s _ = 0ℚ

t-half : exit-t cases ≡ (+ 1) / 2
t-half = refl

s-half : entry-s cases ≡ (+ 1) / 2
s-half = refl
