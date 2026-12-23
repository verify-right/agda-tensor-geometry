{-# OPTIONS --safe --without-K #-}
-- Specialization profiles over 𝔽₂[t], computed from the generic Smith algorithm and checked by `refl`.
--   diag(1, t²)         R = 2, σ = (0, 2), δ = (0, 0, 2)
--   diag(t, t³)         R = 2, σ = (1, 3), δ = (0, 1, 4)
--   [[t, t], [t, t]]    R = 1, σ = (1)
--   [[t, 1], [t², t]]   R = 1, σ = (0)        (`Algebra.PolynomialSmithExample`)
--   2 × 3 with a zero row, and the zero matrix.
-- `z0` counts the pivots of order 0: the rank of A(0) (`Algebra.SpecializationProfile.Evaluation`).
module Algebra.SpecializationProfileExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Polynomial.Base isField using (Poly; polyRing)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfile isField _≟_ inverse nontrivial
open import Algebra.SpecializationProfile.Evaluation isField _≟_ inverse nontrivial using (z0)
open import Algebra.SpecializationProfile.DegreeBudget isField _≟_ inverse nontrivial using (Le; le; degree-budget)
open import Algebra.SpecializationProfile.Compose isField _≟_ inverse nontrivial using (R-invariant; δ-invariant; σ-invariant; transfer)
open import Matrix.Equivalence polyRing using (refl-equivalent)
open import Data.Nat.Base using (_≤_; s≤s; z≤n; zero; suc)
  renaming (_*_ to _*ℕ_)
open import Algebra.SmithShape polyRing using (Result; normal)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_×_; _,_)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)

-- 1, t, t², t³.
t⁰ t¹ t² t³ : Poly
t⁰ = i ∷ []
t¹ = o ∷ i ∷ []
t² = o ∷ o ∷ i ∷ []
t³ = o ∷ o ∷ o ∷ i ∷ []

open import Data.List.Base using (map; upTo)
open import Algebra.SmithShape polyRing using (Smith)

-- The orders σ 0 … σ (R−1) and the sums δ 0 … δ R.
orders : ∀ {m n} {B : Matrix m n} → Smith B → List ℕ
orders P = map (σ P) (upTo (rk P))

sums : ∀ {m n} {B : Matrix m n} → Smith B → List ℕ
sums P = map (δ P) (upTo (ℕ.suc (rk P)))
  where import Data.Nat.Base as ℕ

diag12 diag13 hot : Matrix 2 2
diag12 zero zero = t⁰
diag12 (suc _) (suc _) = t²
diag12 _ _ = []
diag13 zero zero = t¹
diag13 (suc _) (suc _) = t³
diag13 _ _ = []
hot _ _ = t¹

-- [[t, 1], [t², t]], the matrix of `Algebra.PolynomialSmithExample`.
smithEx : Matrix 2 2
smithEx zero zero = t¹
smithEx zero (suc _) = t⁰
smithEx (suc _) zero = t²
smithEx (suc _) (suc _) = t¹

-- 2 × 3: rows (t, 0, t²) and (0, 0, 0).
zeroRow : Matrix 2 3
zeroRow zero zero = t¹
zeroRow zero (suc (suc _)) = t²
zeroRow _ _ = []

-- 3 × 2: the transpose.
zeroCol : Matrix 3 2
zeroCol zero zero = t¹
zeroCol (suc (suc _)) zero = t²
zeroCol _ _ = []

zeroM : Matrix 2 3
zeroM _ _ = []

-- A degree-1 matrix: diag(t, t) has δ R = 2 = a·R for a = 1.
diag11 : Matrix 2 2
diag11 zero zero = t¹
diag11 (suc _) (suc _) = t¹
diag11 _ _ = []

private
  P₁₂ = normal (smith diag12)
  P₁₃ = normal (smith diag13)
  P-hot = normal (smith hot)
  P-ex = normal (smith smithEx)
  P-row = normal (smith zeroRow)
  P-col = normal (smith zeroCol)
  P-0 = normal (smith zeroM)
  P₁₁ = normal (smith diag11)

diag12-orders : orders P₁₂ ≡ 0 ∷ 2 ∷ []
diag12-orders = refl
diag12-sums : sums P₁₂ ≡ 0 ∷ 0 ∷ 2 ∷ []
diag12-sums = refl

diag13-orders : orders P₁₃ ≡ 1 ∷ 3 ∷ []
diag13-orders = refl
diag13-sums : sums P₁₃ ≡ 0 ∷ 1 ∷ 4 ∷ []
diag13-sums = refl

hot-orders : orders P-hot ≡ 1 ∷ []
hot-orders = refl

smith-orders : orders P-ex ≡ 0 ∷ []
smith-orders = refl

zeroRow-orders : orders P-row ≡ 1 ∷ []
zeroRow-orders = refl

zeroCol-orders : orders P-col ≡ 1 ∷ []
zeroCol-orders = refl

zero-orders : orders P-0 ≡ []
zero-orders = refl

-- δ R = a·R with a = 1 and R = 2: the degree budget is attained.
tight : sums P₁₁ ≡ 0 ∷ 1 ∷ 2 ∷ []
tight = refl

-- Ranks at t = 0: diag(1, t²) has A(0) = diag(1, 0), diag(t, t³) has A(0) = 0.
rank0-diag12 : z0 P₁₂ ≡ 1
rank0-diag12 = refl
rank0-diag13 : z0 P₁₃ ≡ 0
rank0-diag13 = refl
rank0-hot : z0 P-hot ≡ 0
rank0-hot = refl
rank0-smith : z0 P-ex ≡ 1
rank0-smith = refl
rank0-zeroRow : z0 P-row ≡ 0
rank0-zeroRow = refl
rank0-zero : z0 P-0 ≡ 0
rank0-zero = refl

-- The degree budget for diag(t, t) with entries of degree ≤ 1: δ R = 2 ≤ 1·2, attained (`tight`).
diag11-le : ∀ i j → Le 1 (diag11 i j)
diag11-le zero zero = le λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc n)) _ → refl }
diag11-le zero (suc zero) = le λ _ _ → refl
diag11-le (suc zero) zero = le λ _ _ → refl
diag11-le (suc zero) (suc zero) = le λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc n)) _ → refl }

budget : δ P₁₁ 2 ≤ 1 *ℕ 2
budget = degree-budget (smith diag11) 1 diag11-le

-- Invariance under equivalence, for the trivial equivalence and the Smith form of diag(1, t²): the orders are read
-- off from either Smith form of an equivalent matrix.
invariant-R : R (smith diag12) ≡ R (transfer refl-equivalent (smith diag12))
invariant-R = R-invariant refl-equivalent (smith diag12) (smith diag12)

invariant-σ : σ (normal (smith diag12)) 1 ≡ σ (normal (smith diag12)) 1
invariant-σ = σ-invariant refl-equivalent (smith diag12) (smith diag12) 1 (s≤s (s≤s z≤n))
