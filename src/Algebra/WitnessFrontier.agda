{-# OPTIONS --safe --without-K #-}
-- Pareto frontier of witnesses graded by (peak, retain), the componentwise order on ℕ × ℕ.
--
-- A candidate pairs a witness with its profile (peak, retain).  `a ⊑ b` says a's profile is at most
-- b's in both components.  `frontier xs` keeps the candidates that no other candidate strictly improves:
-- x is dropped when some y in xs has y ⊑ x and not x ⊑ y.  Candidates with equal profiles are all kept,
-- so distinct witnesses with the same grade survive (their later behaviour may differ).
--   `frontier-⊆`      every output is an input
--   `coverage`        every input is above some output
--   `antichain`       outputs are pairwise incomparable up to equal profile (a ⊑ b ⇒ b ⊑ a)
--   `frontier-achieved`, `achieved-by-frontier`   a bound (p, r) is achieved by the frontier iff it is achieved by the input
-- Componentwise minima of profiles are not candidates: see `Algebra.ProfileMinRegression`.
-- Pruning before sequential composition is sound only when composition is monotone in the profile
-- (`∙-mono-peak`, `∙-mono-retain` there) and the candidates solve the same task with the same interface.
module Algebra.WitnessFrontier (W : Set) where

open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.List.Base using (List; filter)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_; ¬?)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

record Cand : Set where
  constructor cand
  field
    wit    : W
    peak   : ℕ
    retain : ℕ

open Cand

infix 4 _⊑_ _⊑?_
_⊑_ : Cand → Cand → Set
a ⊑ b = peak a ≤ peak b × retain a ≤ retain b

_⊑?_ : ∀ a b → Dec (a ⊑ b)
a ⊑? b = (peak a NP.≤? peak b) ×? (retain a NP.≤? retain b)

⊑-refl : ∀ {a} → a ⊑ a
⊑-refl = NP.≤-refl , NP.≤-refl

⊑-trans : ∀ {a b c} → a ⊑ b → b ⊑ c → a ⊑ c
⊑-trans (p , r) (p′ , r′) = NP.≤-trans p p′ , NP.≤-trans r r′

-- y strictly improves x.
Strict : Cand → Cand → Set
Strict y x = y ⊑ x × ¬ (x ⊑ y)

Strict? : ∀ y x → Dec (Strict y x)
Strict? y x = (y ⊑? x) ×? ¬? (x ⊑? y)

Keep : List Cand → Cand → Set
Keep xs x = ¬ Any (λ y → Strict y x) xs

Keep? : ∀ xs x → Dec (Keep xs x)
Keep? xs x = ¬? (any? (λ y → Strict? y x) xs)

frontier : List Cand → List Cand
frontier xs = filter (Keep? xs) xs

frontier-⊆ : ∀ xs {x} → x ∈ frontier xs → x ∈ xs
frontier-⊆ xs h = proj₁ (∈-filter⁻ (Keep? xs) h)

frontier-keep : ∀ xs {x} → x ∈ frontier xs → Keep xs x
frontier-keep xs h = proj₂ (∈-filter⁻ (Keep? xs) {xs = xs} h)

frontier-∈ : ∀ xs {x} → x ∈ xs → Keep xs x → x ∈ frontier xs
frontier-∈ xs x∈ k = ∈-filter⁺ (Keep? xs) x∈ k

antichain : ∀ xs {a b} → a ∈ frontier xs → b ∈ frontier xs → a ⊑ b → b ⊑ a
antichain xs {a} {b} a∈ b∈ ab with b ⊑? a
... | yes ba = ba
... | no ¬ba = contradiction (lose (frontier-⊆ xs a∈) (ab , ¬ba)) (frontier-keep xs b∈)

-- Rank of a candidate; a strict improvement lowers it.
rank : Cand → ℕ
rank x = peak x + retain x

strict-rank : ∀ {y x} → Strict y x → rank y < rank x
strict-rank {y} {x} ((p , r) , ¬xy) with peak x NP.≤? peak y | retain x NP.≤? retain y
... | yes px | yes rx = contradiction (px , rx) ¬xy
... | no ¬px | _      = NP.+-mono-<-≤ (NP.≰⇒> ¬px) r
... | yes _  | no ¬rx = NP.+-mono-≤-< p (NP.≰⇒> ¬rx)

-- Every input is above some output.
coverage : ∀ xs {x} → x ∈ xs → ∃ λ y → y ∈ frontier xs × y ⊑ x
coverage xs {x} x∈ = <-rec P step (rank x) x refl x∈
  where
  P : ℕ → Set
  P n = ∀ x → rank x ≡ n → x ∈ xs → ∃ λ y → y ∈ frontier xs × y ⊑ x
  step : ∀ n → (∀ {m} → m < n → P m) → P n
  step n ih x refl x∈ with Keep? xs x
  ... | yes k = x , frontier-∈ xs x∈ k , ⊑-refl {x}
  ... | no ¬k with any? {P = λ y → Strict y x} (λ y → Strict? y x) xs
  ...   | no ¬a = contradiction ¬a ¬k
  ...   | yes a with find a
  ...     | y , y∈ , s with ih (strict-rank {y} {x} s) y refl y∈
  ...       | z , z∈ , zy = z , z∈ , ⊑-trans {z} {y} {x} zy (proj₁ s)

-- A bound (p, r) is achieved by a candidate with profile at most (p, r).
Achieved : List Cand → ℕ → ℕ → Set
Achieved xs p r = ∃ λ x → x ∈ xs × peak x ≤ p × retain x ≤ r

frontier-achieved : ∀ xs p r → Achieved (frontier xs) p r → Achieved xs p r
frontier-achieved xs p r (x , x∈ , h) = x , frontier-⊆ xs x∈ , h

achieved-by-frontier : ∀ xs p r → Achieved xs p r → Achieved (frontier xs) p r
achieved-by-frontier xs p r (x , x∈ , px , rx) with coverage xs x∈
... | y , y∈ , (py , ry) = y , y∈ , NP.≤-trans py px , NP.≤-trans ry rx
