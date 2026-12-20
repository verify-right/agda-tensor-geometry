{-# OPTIONS --safe --without-K #-}
-- Some entry of a nonempty finite family of naturals is at most the mean.
--
-- For c : Fin n → ℕ with n ≥ 1 and natural u, v:
--
--   `least`       c (argmin c) ≤ c j for every index j;
--   `*-≤-sum`     a common lower bound b of all entries gives n · b ≤ Σ c;
--   `mean-block`  v · Σ c ≤ n · u  implies  v · c (argmin c) ≤ u;
--   `mean-index`  the same as a dependent pair: an index and its bound.
--
-- So the hypothesis says that the mean Σ c / n is at most u / v, and the
-- conclusion says that a least entry is at most u / v; neither side divides.
--
-- Proof. Let m be a least entry. Then n · m ≤ Σ c, so
-- n · (v · m) = v · (n · m) ≤ v · Σ c ≤ n · u, and cancelling n ≥ 1 gives
-- v · m ≤ u.
--
-- Assumptions. The family must be nonempty: for n = 0 the hypothesis
-- 0 ≤ 0 holds but there is no index. Nonemptiness enters only as the default
-- index 0 of `argmin`. Positivity of v is not needed: for v = 0 the
-- conclusion 0 ≤ u holds at every index.
--
-- Computation. `argmin` is the standard library's `Data.List.Extrema.argmin`
-- over the list `allFin n`, so the index is computed by a list scan and
-- `least` is its universal property `f[argmin]≤f[xs]`.
--
-- Context. In the proof of Theorem 8.1 (Modular approximation of shared
-- labels), §8.2, paragraph "Singleton supports", of "Arithmetic tensor
-- geometry" (OpenAI, December 11, 2026 edition), "Averaging the squared
-- relative errors gives a slice with relative error at most ϵ":
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=31
-- `mean-block` is that averaging step: for squared errors cᵢ / D over a
-- common denominator D and ϵ² = a / v, take u = a · D. It does not construct
-- the slices or prove their equal Frobenius norms.
module Arithmetic.MeanBlock where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _≤_; z≤n)
open import Data.Nat.Properties
  using ( ≤-totalOrder; +-mono-≤; *-monoʳ-≤; *-cancelˡ-≤
        ; *-commutativeSemigroup; +-0-commutativeMonoid; module ≤-Reasoning )
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (allFin)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.List.Extrema ≤-totalOrder using (f[argmin]≤f[xs]) renaming (argmin to argminᴸ)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroupProperties

private
  module Mul = CommutativeSemigroupProperties *-commutativeSemigroup

-- An index of a least entry.
argmin : ∀ {m} → (Fin (suc m) → ℕ) → Fin (suc m)
argmin {m} c = argminᴸ c zero (allFin (suc m))

least : ∀ {m} (c : Fin (suc m) → ℕ) (j : Fin (suc m)) → c (argmin c) ≤ c j
least {m} c j = lookup (f[argmin]≤f[xs] {f = c} zero (allFin (suc m))) (∈-allFin j)

-- n copies of a common lower bound are at most the sum.
*-≤-sum : ∀ {n} (c : Fin n → ℕ) {b : ℕ} → (∀ i → b ≤ c i) → n * b ≤ sum c
*-≤-sum {zero}  c h = z≤n
*-≤-sum {suc n} c h = +-mono-≤ (h zero) (*-≤-sum (λ i → c (suc i)) (λ i → h (suc i)))

mean-block : ∀ {m} (c : Fin (suc m) → ℕ) (u v : ℕ) →
             v * sum c ≤ suc m * u → v * c (argmin c) ≤ u
mean-block {m} c u v avg = *-cancelˡ-≤ (suc m) (begin
  suc m * (v * c (argmin c))  ≡⟨ Mul.x∙yz≈y∙xz (suc m) v (c (argmin c)) ⟩
  v * (suc m * c (argmin c))  ≤⟨ *-monoʳ-≤ v (*-≤-sum c (least c)) ⟩
  v * sum c                   ≤⟨ avg ⟩
  suc m * u                   ∎)
  where open ≤-Reasoning

mean-index : ∀ {m} (c : Fin (suc m) → ℕ) (u v : ℕ) →
             v * sum c ≤ suc m * u → Σ[ i ∈ Fin (suc m) ] v * c i ≤ u
mean-index c u v avg = argmin c , mean-block c u v avg
