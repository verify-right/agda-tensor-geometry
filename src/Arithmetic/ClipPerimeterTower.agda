{-# OPTIONS --safe --without-K #-}
-- Clipping a polygon whose edge lengths lie in a radical tower.
--
-- In K = ℚ[√5][√2] (Arithmetic.RadicalTowerOrder) the lengths of
-- Arithmetic.OrderedDomainLength satisfy all hypotheses of
-- Arithmetic.ClipPerimeter.clip-perimeter-rel, but not its absolute form: the
-- vector (2,3) has norm² = 13, which is not a square in K, so it has no length.
-- (The vector (1,3) has length √10 = √5 √2 ∈ K.) The relative form asks for
-- lengths only of the vectors the cut uses. For any polygon and finite list of
-- cuts, Arithmetic.ClipPerimeterFinite builds a tower containing all of them.
--
-- Polygon (1,2) → (0,0) → (1,1) → (1,2) with edges (−1,−2), (1,1), (0,1) of
-- lengths √5, √2, 1, cut by y ≥ 1 (u = (0,1), c = 1), starting at the top
-- vertex. The cut is D₁ = [], ed = (−1,−2) at t = 1/2, D₃ = U₁ = [],
-- ed′ = (1,1) at s = 1, U₃ = [(0,1)]. The cut-off run is
-- (1/2)(−1,−2), (1,1) with sum (1/2, 0). The hypotheses of `Closed X` hold:
-- the vectors needing lengths are the three edges, (1/2)(−1,−2) and
-- (1/2)(−1,−2) + (1,1) = (1/2, 0) of length 1/2.
--
-- The same computation for u = (0,1) and any rational 0 < c ≤ 1 gives
-- t = 1 − c/2, s = c, a run with sum (c/2, 0), and suffix sums of length c/2,
-- (c/2)√5 and c√2: all in K. For 1 < c < 2 the run contains
-- (1,1) + (0,c−1) of norm² 1 + c²; this is not covered by the hypothesis in
-- general (c = 3/2 gives 13/4).
module Arithmetic.ClipPerimeterTower where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipDecompExample using (n; m)
open import Arithmetic.ClipExit using (Walk)
open import Arithmetic.ClipPerimeter
open import Arithmetic.ClipWalk using (walk-total)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.RadicalTowerOrderExample using (T; s2; s5; one; len₁; len₂; len₃; nn; module L)
open import Arithmetic.RadicalTowerOrder using (module Level)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _≤_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

open Level T using (K; embedding)
open Embedding embedding using (ι)
open OrderedDomain K using (Carrier; _+_; 0#) renaming (_≤_ to _≤K_)

u : ℚ × ℚ
u = 0ℚ , n 1

D U : List (ℚ × ℚ)
D = (m 0 , m 1) ∷ []
U = (n 1 , n 1) ∷ (0ℚ , n 1) ∷ []

p₀ : ℚ × ℚ
p₀ = n 1 , n 2

W : Walk p₀ (D ++ U) p₀
W = walk-total p₀ (D ++ U)

fall : All (λ e → dot u e ≤ 0ℚ) D
fall = toWitness {a? = _ Q.≤? _} tt ∷ []

rise : All (λ e → 0ℚ ≤ dot u e) U
rise = toWitness {a? = _ Q.≤? _} tt ∷ toWitness {a? = _ Q.≤? _} tt ∷ []

cases : ClipCases u (n 1) p₀ D U
cases = clip-cases u (n 1) p₀ D U W fall rise

IsCut : ∀ {u c p D U} → ClipCases u c p D U → Set
IsCut (cut _ _) = ⊤
IsCut _ = ⊥

getCut : ∀ {u c p D U} (C : ClipCases u c p D U) → IsCut C → Cut u c p D U
getCut (cut _ X) _ = X

X : Cut u (n 1) p₀ D U
X = getCut cases tt

half : ℚ
half = (+ 1) / 2

-- Lengths of the vectors used by the cut.
ed-len : L.IsLenK (Cut.ed X) s5
ed-len = LengthLaws.len-neg L.lengths len₃

chord-len : L.IsLenK (half , 0ℚ) (ι half)
chord-len = L.mkLen (nn (ι half) tt) refl

closed : Closed L.group L.lengths X
closed = closed-from-edges L.group L.lengths L.scaling L.homogeneous X
  [] [] ((one , len₂) ∷ []) (s5 , ed-len) (s2 , len₁)
  ((ι half , chord-len) , (s2 , L.mkLen (nn s2 tt) refl) , tt)

-- Clipping does not increase the perimeter.
result = clip-perimeter-rel L.group L.lengths L.scaling L.homogeneous X closed

clipped≤original : proj₁ result ≤K proj₁ (proj₂ result)
clipped≤original = proj₂ (proj₂ (proj₂ (proj₂ result)))

-- The original perimeter is √5 + √2 + 1.
original-perimeter : proj₁ (proj₂ result) ≡ s5 + (s2 + (one + 0#))
original-perimeter = refl
