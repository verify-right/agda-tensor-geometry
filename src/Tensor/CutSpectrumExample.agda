{-# OPTIONS --safe --without-K #-}
-- One cut does not decide restriction for three parties (over 𝔽₂).
--
-- Parties A, B, C. The wire Δ_BC(3) = Σ_{s<3} e₀ ⊗ e_s ⊗ e_s has spaces of dimensions (1, 3, 3); the wire
-- Δ_AB(2) = Σ_{s<2} e_s ⊗ e_s ⊗ e₀ has dimensions (2, 2, 1). Their flattening ranks, computed by `Solve.rank`:
--   cut A | BC:  1 for Δ_BC(3),  2 for Δ_AB(2)   (`A-ranks`),
--   cut B | AC:  3 for Δ_BC(3),  2 for Δ_AB(2)   (`B-ranks`).
-- The A test is strict, and for matrices it suffices: every Kronecker power of the A flattening of Δ_BC(3) is a matrix
-- restriction of the same power of the A flattening of Δ_AB(2) (`A-restricts`, from `Tensor.CutSpectrum.from-rank`).
-- The B flattenings obstruct at every positive power, since 3^k > 2^k (`B-obstructs`). So Δ_BC(3)^⊗k is not a
-- restriction of Δ_AB(2)^⊗k for any k ≥ 1, although the A cut alone allows it.
-- The last step assumes the client obligation of `Tensor.CutSpectrum`: flattening sends a tensor restriction to a
-- matrix restriction and ⊗ to the Kronecker product, up to row and column permutations. It is not proved here.
-- Compare Lemma 2.2 of "Euclidean geometry in the asymptotic spectrum of tensors", which needs a strict inequality at
-- every spectral point; here the B flattening violates it.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
module Tensor.CutSpectrumExample where

open import Data.Nat.Base using (ℕ; suc; _*_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import Tensor.CutSpectrum isField inverse nontrivial using (_≼_; power-from-rank; power-obstruction)

-- A tensor on three parties, in coordinates.
Tensor₃ : ℕ → ℕ → ℕ → Set
Tensor₃ a b c = Fin a → Fin b → Fin c → F

-- Flattenings across A | BC and B | AC; a column index of Fin (m * n) is a pair by `remQuot`, as in `Matrix.Kronecker`.
flatA : ∀ {a b c} → Tensor₃ a b c → Matrix a (b * c)
flatA {b = b} {c} T x j = T x (proj₁ (remQuot {b} c j)) (proj₂ (remQuot {b} c j))

flatB : ∀ {a b c} → Tensor₃ a b c → Matrix b (a * c)
flatB {a} {c = c} T y j = T (proj₁ (remQuot {a} c j)) y (proj₂ (remQuot {a} c j))

δ : ∀ {n} → Fin n → Fin n → F
δ x y = if does (x ≟ y) then i else o

wireBC : Tensor₃ 1 3 3
wireBC _ y z = δ y z

wireAB : Tensor₃ 2 2 1
wireAB x y _ = δ x y

A-ranks : Solve.rank (flatA wireBC) ≡ 1 × Solve.rank (flatA wireAB) ≡ 2
A-ranks = refl , refl

B-ranks : Solve.rank (flatB wireBC) ≡ 3 × Solve.rank (flatB wireAB) ≡ 2
B-ranks = refl , refl

A-restricts : ∀ k → KR.power k (flatA wireBC) ≼ KR.power k (flatA wireAB)
A-restricts = power-from-rank (flatA wireBC) (flatA wireAB) (s≤s z≤n)

B-obstructs : ∀ k → ¬ (KR.power (suc k) (flatB wireBC) ≼ KR.power (suc k) (flatB wireAB))
B-obstructs = power-obstruction (flatB wireBC) (flatB wireAB) (s≤s (s≤s (s≤s z≤n)))
