{-# OPTIONS --safe --without-K #-}
-- Length-defect perturbations: D₂ = D₁ + w·val(x ∧ Q).
--
-- Model of Prop. 13 of the BKF filtration-perturbation estimate
--     0 ≤ t_{F}(M₂)(s) − t_{F}(M₁)(s) ≤ (q−1)·length Q       (Q = M₂/M₁),
-- in the lattice of sub-objects of the larger object: the second degree differs from the first by
-- `w·val(x ∧ Q)` where val is the length valuation (log-cardinality for finite abelian groups,
-- dimension for vector spaces). Two facts, both finite arithmetic:
--   * `lip-defect`: the defect has rank budget w, independent of the base degree D₁;
--   * `defect-range`: 0 ≤ defect(x) ≤ w·val Q.
-- Consequently `HN.StabilityFlags…perturbation-bound` applies with Bd = w.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.LengthBudget {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ) renaming (_*_ to _*ₙ_; _+_ to _+ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
open import Data.Integer.Properties as ℤP using (≤-trans; ≤-reflexive)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)
import HN.WeightedDegree L as WD
open import HN.PerturbationBudget L using (module Budget)
open import HN.PerturbationBound L using (module Pairs; mono-left)

module Defect (V : Valuation) where
  open Valuation V
  open WD.Core V using (Dℕ; Dμ)
  open Budget V

  defect : ℕ → A → A → ℤ
  defect w Q x = + w * + val (x ∧ Q)

  lip-defect : ∀ w Q → Pairs.Lip V (defect w Q) (+ w)
  lip-defect w Q = lip-budget {Δ = defect w Q} {B = + w * + 1} {B′ = + w} (mul1 (+ w)) (lip-scale {Δ = λ x → + val (x ∧ Q)} {B = + 1} w (lip-meet Q))
    where mul1 : ∀ x → x * (+ 1) ≡ x
          mul1 = solve-∀

  defect-range : ∀ w Q x → (0ℤ ≤ᶻ defect w Q x) × (defect w Q x ≤ᶻ + w * + val Q)
  defect-range w Q x =
    PE.subst (0ℤ ≤ᶻ_) (ℤP.pos-* w (val (x ∧ Q))) (Data.Integer.Base.+≤+ ℕ.z≤n)
    , mono-left (+ w) _ _ (Data.Integer.Base.+≤+ ℕ.z≤n) (Data.Integer.Base.+≤+ (val-mono (x∧y≤y x Q)))

  -- extending a weight family by (w, Q) perturbs the degree by the length defect
  extend-defect : ∀ w Q μ x → Dμ ((w , Q) ∷ μ) x - Dμ μ x ≡ defect w Q x
  extend-defect w Q μ x = PE.trans (PE.cong (λ t → t - + Dℕ μ x) (ℤP.pos-+ (w *ₙ val (x ∧ Q)) (Dℕ μ x)))
    (PE.trans (cancel (+ (w *ₙ val (x ∧ Q))) (+ Dℕ μ x)) (ℤP.pos-* w (val (x ∧ Q))))
    where
    cancel : ∀ a d → (a + d) - d ≡ a
    cancel = solve-∀

  lip-extend : ∀ w Q μ → Pairs.Lip V (λ x → Dμ ((w , Q) ∷ μ) x - Dμ μ x) (+ w)
  lip-extend w Q μ = lip-cong {defect w Q} {λ x → Dμ ((w , Q) ∷ μ) x - Dμ μ x} {+ w} (λ x → PE.sym (extend-defect w Q μ x)) (lip-defect w Q)
