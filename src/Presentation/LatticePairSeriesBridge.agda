{-# OPTIONS --safe --without-K #-}
-- Relative position of a lattice pair over F₂[X]/(X³), from the general chain-ring Smith form and valuation.
--
-- `Algebra.TruncatedSeriesSmith` (agda-linear-algebra) gives the Smith form D of a matrix over K[X]/(Xⁿ) for any field K;
-- `Polynomial.TruncatedChain.val` (agda-polynomial-algebra) is the X-adic valuation, with p ∣ q ⇔ val p ≤ val q
-- (`val-div`, `val-div⁻`). Here K = F₂ and n = 3, and M = [[X, X²], [0, X]]. The diagonal exponents (val D₀₀, val D₁₁)
-- are the relative position of the lattice M·R² against R²; `Arithmetic.TruncatedLatticePair.rel-total` gives the
-- Hodge degree. This replaces the tabulated valuation of `Presentation.LatticePairSmithBridge` by the general one.
-- Scope: the valuation and Smith form are general; the identification of the exponent sum with the length of
-- R²/M·R² is by the definition of `total`, not proved.
module Presentation.LatticePairSeriesBridge where

open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (+_; _-_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_; contradiction)
open import Relation.Nullary.Decidable using (from-yes; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable using (ring; modular; laws?)

K : CommutativeRing _ _
K = ring (modular 1) (from-yes (laws? (modular 1)))

0ᶠ 1ᶠ : Fin 2
0ᶠ = zero
1ᶠ = suc zero

zero?ᴷ : ∀ (a : Fin 2) → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K))
zero?ᴷ a = a ≟ 0ᶠ

inv : ∀ (a : Fin 2) → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
      Data.Product.Base.∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K)
inv zero nz = contradiction refl nz
inv (suc zero) nz = 1ᶠ , refl

import Algebra.TruncatedSeriesSmith K zero?ᴷ inv 3 as S
open import Algebra.SmithShape (S.R) using (Result)
open import Polynomial.TruncatedChain K zero?ᴷ inv using (val; outside; outside-total)
open import Matrix.Base (CommutativeRing.semiring S.R)
open import Lattice.ExponentVectors 0 using (total)
open import Arithmetic.TruncatedLatticePair using (rel; stotal; rel-total)

X X² : List (Fin 2)
X = 0ᶠ ∷ 1ᶠ ∷ []
X² = 0ᶠ ∷ 0ᶠ ∷ 1ᶠ ∷ []

M : Matrix 2 2
M zero zero = X
M zero (suc zero) = X²
M (suc zero) zero = []
M (suc zero) (suc zero) = X

exps : Fin 2 → ℕ
exps i = val 3 (Result.D (S.smith M) i i)

std : Fin 2 → ℕ
std _ = 0

exps-value : (exps zero ≡ 1) × (exps (suc zero) ≡ 1)
exps-value = refl , refl

degree : stotal {2} (rel {2} std exps) ≡ (+ (total exps)) - (+ (total std))
degree = rel-total {2} std exps

-- The monomials Xᵏ eᵢ (k < 3) outside the column span of the diagonal form: a count for each diagonal entry,
-- equal to its valuation by `Polynomial.TruncatedChain.outside-total`. Their total is the exponent total.
nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))
nz1 ()

missing : Fin 2 → ℕ
missing i = outside nz1 3 (Result.D (S.smith M) i i) 3 NP.≤-refl

missing≡exps : ∀ i → missing i ≡ exps i
missing≡exps i = outside-total nz1 3 (Result.D (S.smith M) i i)

missing-total : missing zero + (missing (suc zero) + 0) ≡ total exps
missing-total = refl

-- The K-dimension of R²/M·R² is Σᵢ val dᵢ = total exps: `Algebra.TruncatedSeriesLength` gives K-linear coordinates
-- on the quotient indexed by `Index M`, and `Index M` is in bijection with `Fin (length M)`.
import Algebra.TruncatedSeriesLength K zero?ᴷ inv 3 as L

length≡total : L.length M ≡ total exps
length≡total = refl
