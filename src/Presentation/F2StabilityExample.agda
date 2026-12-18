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
