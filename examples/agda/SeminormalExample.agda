{-# OPTIONS --safe --without-K #-}
-- The shape (2,2): two standard tableaux, one swap, Δ = ±2, ‖s_{t₁}‖² = 3 and det G = 3·4 = 12.
--
--   t₁ = [1 2 | 3 4]      t₂ = [1 3 | 2 4]      (rows separated by |)
--
-- The tableaux differ by exchanging 2 and 3.  In t₂ the entry 3 sits in the box (row 0, col 1) of content 1 and the entry 2
-- in (row 1, col 0) of content −1, so Δ = 1 − (−1) = 2; in t₁ the roles are exchanged and Δ = −2.
-- With the Gram matrix G = [[4,2],[2,4]] of v_{t₂}, v_{t₁} (v_{t₂} = s_{t₂}), Gram–Schmidt gives s_{t₁} = v_{t₁} − ½ v_{t₂},
-- ‖s_{t₁}‖² = 4 − 2·½·2 + ¼·4 = 3 = (1 − 1/Δ²)·4, and det G = 12 = ‖s_{t₁}‖²‖s_{t₂}‖².
-- The matrix G and the values 4 and 3 are taken from the review notes of Chen–Yuan arXiv:2611.28474v2, Example 4.18,
-- as quoted there (not checked against the paper); the checks below verify the arithmetic and the swap legality.

module SeminormalExample where

open import Arithmetic.ContentSwapRatio
open import Arithmetic.SYTConnect
open import Arithmetic.SeminormalDet
open import Arithmetic.YoungDiagram
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Rational.Base using (ℚ; _/_; _+_; _*_; _-_)
open import Data.Vec.Base using (_∷_; [])
open import Data.Vec.Relation.Unary.All using (All) renaming (_∷_ to _∷ᴬ_; [] to []ᴬ)
open import Data.Vec.Relation.Unary.Linked using ([-]) renaming (_∷_ to _∷ᴸ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ν₂₂ : Partition 2
ν₂₂ = (2 ∷ 2 ∷ []) , (s≤s (s≤s z≤n) ∷ᴸ [-])

zeros : All (_≡ 0) (0 ∷ 0 ∷ [])
zeros = refl ∷ᴬ refl ∷ᴬ []ᴬ

t₁ t₂ : SYT 4 ν₂₂
t₁ = grow (there here-last) (grow (there here-last) (grow (here z≤n) (grow (here z≤n) (nil zeros))))
t₂ = grow (there here-last) (grow (here (s≤s z≤n)) (grow (there here-last) (grow (here z≤n) (nil zeros))))

-- Swapping the entries 2 and 3 is legal (S8a).
t₁~t₂ : Swap t₁ t₂
t₁~t₂ = swap-under (there here-last)
  (swap-top (there here-last) (here z≤n) (here (s≤s z≤n)) (there here-last) (grow (here z≤n) (nil zeros)))

-- Contents: Δ = −2 for t₁ and Δ = 2 for t₂ (S8b).
Δ-t₁ : Δ-top (2 ∷ 1 ∷ []) (suc zero) zero ≡ -[1+ 1 ]
Δ-t₁ = refl

Δ-t₂ : Δ-top (2 ∷ 1 ∷ []) zero (suc zero) ≡ + 2
Δ-t₂ = refl

-- Ratio at Δ = 2: (Δ+1)/Δ = 3/2 = (1 − 1/4)·(Δ/(Δ−1)) = (3/4)·2.
ratio₂ : (( + 2 / 1) + (+ 1 / 1)) * (+ 1 / 2) ≡ ((+ 1 / 1) - (+ 1 / 2) * (+ 1 / 2)) * ((+ 2 / 1) * (+ 1 / 1))
ratio₂ = swap-ratio (+ 2 / 1) (+ 1 / 2) (+ 1 / 1) refl refl

-- Gram–Schmidt for G = [[4,2],[2,4]], κ = 1/2: ‖s_{t₁}‖² = 3 and det G = 12 = 3·4 (S8e, rank 2).
norm-t₁ : norm² (+ 4 / 1) (+ 2 / 1) (+ 4 / 1) (+ 1 / 2) ≡ + 3 / 1
norm-t₁ = refl

det-G : (+ 4 / 1) * (+ 4 / 1) - (+ 2 / 1) * (+ 2 / 1) ≡ (+ 3 / 1) * (+ 4 / 1)
det-G = refl

det-G′ : (+ 4 / 1) * (+ 4 / 1) - (+ 2 / 1) * (+ 2 / 1) ≡ norm² (+ 4 / 1) (+ 2 / 1) (+ 4 / 1) (+ 1 / 2) * (+ 4 / 1)
det-G′ = gram2-det (+ 4 / 1) (+ 2 / 1) (+ 4 / 1) (+ 1 / 2) refl
