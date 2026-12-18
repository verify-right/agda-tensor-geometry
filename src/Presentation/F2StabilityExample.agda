{-# OPTIONS --safe --without-K #-}
-- Stability of HN flags on the subspaces of F₂²: two degrees with different HN flags.
--
-- D  = 3·dim(x∧A) + dim(x∧B) + dim(x∧C)   has HN flag 0 ⊂ A ⊂ F₂², slopes 3, 2.
-- D′ = dim(x∧A) + 3·dim(x∧B) + dim(x∧C)   has HN flag 0 ⊂ B ⊂ F₂², slopes 3, 2.
-- Both denominators are 1, so N = 1. The flags are in cells (A/0, F₂²/B) and (F₂²/A, B/0),
-- each of multiplicity 1, hence d² = (3−2)² + (2−3)² = 2, while
-- (D−D′)(F) − (D−D′)(F′) = 2 − (−2) = 4: `stability` gives 2 ≤ 4.
module Presentation.F2StabilityExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; +<+; _*_; _-_) renaming (_≤_ to _≤ᶻ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Presentation.F2Example
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing F₂ using (isCommutativeRing)
open import Presentation.Subspace isCommutativeRing inverse nontrivial 2
import HN.Covers as Cov
import HN.Series as Ser
import HN.StabilityFlags subspaces as SF

μ′ : List (ℕ × Sub)
μ′ = (1 , LA) ∷ (3 , LB) ∷ (1 , LC) ∷ []

D′ : Sub → ℤ
D′ = W.Dμ μ′

module C′ = Cov.Core subspaces dimension strict D′ (W.Dμ-cong μ′) (W.Dμ-super μ′)
open Ser.Core subspaces dimension strict D′ (W.Dμ-cong μ′) (W.Dμ-super μ′) using ()
  renaming (HN to HN′; stepF to stepF′; nilF to nilF′)

Bot≤LB : Bot ≤ LB
Bot≤LB = by-check Bot LB _
LB≤Top : LB ≤ Top
LB≤Top = by-check LB Top _

series′ : HN′ Bot Top
series′ = stepF′ {a = Bot} {m = LB} {b = Top} (C′.cover-semistable {Bot} {LB} Bot≤LB refl) LB≤Top (+<+ (s≤s z≤n))
           (stepF′ {a = LB} {m = Top} {b = Top} (C′.cover-semistable {LB} {Top} LB≤Top refl) (≤-id {Top}) (+<+ (s≤s (s≤s (s≤s z≤n))))
             (nilF′ {a = Top} {b = Top} (≤-id {Top} , ≤-id {Top})))

module N = SF.Normalised dimension strict D (W.Dμ-cong μ) (W.Dμ-super μ) D′ (W.Dμ-cong μ′) (W.Dμ-super μ′) 0 0 {Bot} {Top}
module R = N.Result series series′ refl refl

-- the data of the theorem, computed
dist²-value : R.dist² ≡ + 2
dist²-value = refl

bound-value : N.N * (R.IDof N.Δ R.n₁ R.gg₁ R.Fc₁ - R.IDof N.Δ R.n₂ R.gg₂ R.Fc₂) ≡ + 4
bound-value = refl

-- the theorem, instantiated
stability-F₂ : R.dist² ≤ᶻ N.N * (R.IDof N.Δ R.n₁ R.gg₁ R.Fc₁ - R.IDof N.Δ R.n₂ R.gg₂ R.Fc₂)
stability-F₂ = R.stability

------------------------------------------------------------------------
-- Common apartment: the atoms e₁ = (1,0) and e₂ = (0,1). e₁ lies in piece 0 of 0 ⊂ A ⊂ F₂² and in
-- piece 1 of 0 ⊂ B ⊂ F₂²; e₂ in piece 1 and piece 0. Δ = D − D′ has weights δ₁ = Δ(A) = 2, δ₂ = Δ(B) = −2
-- (Δ(F₂²) = 0 = δ₁ + δ₂). Cauchy–Schwarz gives d² ≤ N²·Σδ² = 8; the sharper stability bound is 4.
open import Data.Nat.Base using (_<_; z≤n; s≤s)
open import Data.Integer.Base using (_+_)
import HN.Apartment as Ap
open import Finite.SumZ using (sumZ)

ι κ : ℕ → ℕ
ι 0 = 0
ι _ = 1
κ 0 = 1
κ _ = 0

δ : ℕ → ℤ
δ 0 = + 2
δ _ = -[1+ 1 ]

ι<2 : ∀ k → k < 2 → ι k < 2
ι<2 0 _ = s≤s z≤n
ι<2 1 _ = s≤s (s≤s z≤n)
ι<2 (suc (suc k)) (s≤s (s≤s ()))

κ<2 : ∀ k → k < 2 → κ k < 2
κ<2 0 _ = s≤s (s≤s z≤n)
κ<2 1 _ = s≤s z≤n
κ<2 (suc (suc k)) (s≤s (s≤s ()))

count : ∀ i j → i < R.n₁ → j < R.n₂ → + R.mt i j ≡ sumZ 2 (λ k → Ap.δ₀ (ι k) i * Ap.δ₀ (κ k) j)
count 0 0 _ _ = refl
count 0 1 _ _ = refl
count 1 0 _ _ = refl
count 1 1 _ _ = refl
count (suc (suc i)) _ (s≤s (s≤s ())) _
count 0 (suc (suc j)) _ (s≤s (s≤s ()))
count 1 (suc (suc j)) _ (s≤s (s≤s ()))

add₁ : ∀ i → i < R.n₁ → N.Δ (R.Fc₁ (suc i)) - N.Δ (R.Fc₁ i) ≡ sumZ 2 (λ k → Ap.δ₀ (ι k) i * δ k)
add₁ 0 _ = refl
add₁ 1 _ = refl
add₁ (suc (suc i)) (s≤s (s≤s ()))

add₂ : ∀ j → j < R.n₂ → N.Δ (R.Fc₂ (suc j)) - N.Δ (R.Fc₂ j) ≡ sumZ 2 (λ k → Ap.δ₀ (κ k) j * δ k)
add₂ 0 _ = refl
add₂ 1 _ = refl
add₂ (suc (suc j)) (s≤s (s≤s ()))

apartment-F₂ : R.dist² ≤ᶻ (N.N * N.N) * sumZ 2 (λ k → δ k * δ k)
apartment-F₂ = R.apartment-stability 2 ι κ ι<2 κ<2 δ count add₁ add₂

------------------------------------------------------------------------
-- Rank-Lipschitz perturbation bound (`HN.PerturbationBound`, `HN.PerturbationBudget`).
-- Δ = D − D′ has budget Σw + Σw′ = 5 + 5 = 10, so d² ≤ N²·10²·rank = 1·100·2 = 200.
import HN.PerturbationBudget subspaces as Bud
import HN.PerturbationBound subspaces as PBd

lip-Δ : PBd.Pairs.Lip dimension N.Δ (+ 10)
lip-Δ = Bud.Budget.lip-Δ dimension μ μ′

perturbation-F₂ : R.dist² ≤ᶻ ((N.N * N.N) * (+ 10 * + 10)) * (+ 2)
perturbation-F₂ = R.perturbation-bound (+ 10) lip-Δ
