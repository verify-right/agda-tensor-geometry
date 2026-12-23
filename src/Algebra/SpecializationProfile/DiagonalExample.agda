{-# OPTIONS --safe --without-K #-}
-- diag(t, 1 + t, t³) over 𝔽₂[t]: the pivots are not a divisibility chain. The t-orders are (1, 0, 3); sorted (0, 1, 3).
-- The Smith form computed by the generic algorithm has σ = (0, 1, 3), checked by `refl`, as `diagonal-σ` predicts.
module Algebra.SpecializationProfile.DiagonalExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map; upTo)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; polyRing)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfile isField _≟_ inverse nontrivial
open import Algebra.SpecializationProfile.Diagonal isField _≟_ inverse nontrivial
open import Algebra.SmithShape polyRing using (Result; normal)
open import Matrix.QuotientDiagonal polyRing using (diag)
open import Fin.SelectionSort using (sorting; e)

t¹ t³ 1+t : Poly
t¹ = o ∷ i ∷ []
1+t = i ∷ i ∷ []
t³ = o ∷ o ∷ o ∷ i ∷ []

d : Fin 3 → Poly
d zero = t¹
d (suc zero) = 1+t
d (suc (suc zero)) = t³

-- The orders of the pivots of the computed Smith form.
sigmas : List ℕ
sigmas = map (σ (normal (smith (diag d)))) (upTo 3)

computed : sigmas ≡ 0 ∷ 1 ∷ 3 ∷ []
computed = refl


-- The orders of d and their sorted list, which `diagonal-σ` identifies with `sigmas`.
ords : Fin 3 → ℕ
ords zero = 1
ords (suc zero) = 0
ords (suc (suc zero)) = 3

sorted : map (e (sorting ords)) (upTo 3) ≡ 0 ∷ 1 ∷ 3 ∷ []
sorted = refl
