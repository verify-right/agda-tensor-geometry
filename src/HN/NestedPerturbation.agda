{-# OPTIONS --safe --without-K #-}
-- Instantiating the stability perturbation bound with a nested-lattice defect.
--
-- Perturbing a degree by w·Δ, where Δ(S) = length((L′∩S)/(L∩S)) for a nested pair L ⊆ L′, gives a
-- perturbation of rank budget w (`HN.NestedBudget.weighted-Lip`). Feeding that budget to
-- `HN.StabilityFlags.Main.Both.perturbation-bound` yields, for HN series h₁ of D and h₂ of D + w·Δ
-- between the same endpoints,
--     dist²(h₁, h₂)  ≤  N²·w²·(val (top) − val (bottom)),
-- the P0.3 bound with Bd = w (`bound`).
--
-- One hypothesis cannot be discharged here and is taken as a parameter: the perturbed degree must still
-- be supermodular. Δ is a difference of two supermodular functions — x ↦ val(L′∧x) and x ↦ val(L∧x) are
-- each supermodular, by the modular law — and a difference of supermodular functions need not be
-- supermodular. So `super′` is genuinely extra information about the pair (L, L′) and the weight, not a
-- consequence of the setup. It holds automatically when L = ⊥, the case of `HN.LengthBudget`, since then
-- Δ(S) = val(L′∧S) (`HN.NestedLength.Δ-bot`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.NestedPerturbation {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; Strict; val-cong)
open import HN.PerturbationBound L using (module Pairs)
open import HN.PerturbationBudget L using (module Budget)
import HN.NestedLength L as NL
import HN.NestedBudget L as NB
import HN.StabilityFlags L as SF

module Core (V : Valuation) (strict : Strict V) (Lo Lp : A) (Lo≤Lp : Lo ≤ Lp) (w : ℕ)
            (D : A → ℤ) (congD : ∀ {x y} → x ≈ y → D x ≡ D y)
            (superD : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open NL.Nested V Lo Lp Lo≤Lp using (Δ)
  open NB.Core V Lo Lp Lo≤Lp using (weighted-Lip)
  open Budget V using (Lip; lip-cong)

  Δ-cong : ∀ {x y} → x ≈ y → Δ x ≡ Δ y
  Δ-cong {x} {y} e = PE.cong₂ (λ u v → + u - + v) (meet Lp) (meet Lo)
    where
    meet : ∀ b → val (b ∧ x) ≡ val (b ∧ y)
    meet b = val-cong V (antisym (∧-greatest (x∧y≤x b x) (trans (x∧y≤y b x) (reflexive e)))
                                 (∧-greatest (x∧y≤x b y) (trans (x∧y≤y b y) (reflexive (Eq.sym e)))))

  -- The perturbed degree.
  D′ : A → ℤ
  D′ x = D x + + w * Δ x

  cong′ : ∀ {x y} → x ≈ y → D′ x ≡ D′ y
  cong′ e = PE.cong₂ _+_ (congD e) (PE.cong (+ w *_) (Δ-cong e))

  -- The perturbation D − D′ has budget w.
  perturbation-Lip : Lip (λ x → D x - D′ x) (+ w)
  perturbation-Lip = lip-cong {λ x → 0ℤ - + w * Δ x} {λ x → D x - D′ x} {+ w} shape (lip-neg (λ x → + w * Δ x) {+ w} (weighted-Lip w))
    where
    shape : ∀ x → 0ℤ - + w * Δ x ≡ D x - D′ x
    shape x = r (D x) (+ w * Δ x)
      where r : ∀ u v → 0ℤ - v ≡ u - (u + v)
            r = solve-∀
    lip-neg : ∀ f {B} → Lip f B → Lip (λ x → 0ℤ - f x) B
    lip-neg f {B} l {x} {y} x≤y with l x≤y
    ... | up , down = ZP.≤-trans (ZP.≤-reflexive (flip (f y) (f x))) down
                    , ZP.≤-trans (ZP.≤-reflexive (flip (f x) (f y))) up
      where flip : ∀ u v → (0ℤ - u) - (0ℤ - v) ≡ v - u
            flip = solve-∀

  module _ (super′ : ∀ x y → D′ x + D′ y ≤ᶻ D′ (x ∧ y) + D′ (x ∨ y)) (k₁ k₂ : ℕ) {a b : A} where
    module M = SF.Normalised V strict D congD superD D′ cong′ super′ k₁ k₂ {a} {b}

    module _ (h₁ : M.S₁.HN a b) (h₂ : M.S₂.HN a b)
             (e₁ : M.C₁.denom h₁ ≡ Data.Nat.Base.suc k₁) (e₂ : M.C₂.denom h₂ ≡ Data.Nat.Base.suc k₂) where
      module R = M.Result h₁ h₂ e₁ e₂

      bound : R.dist² ≤ᶻ ((M.N * M.N) * (+ w * + w)) * (+ val (R.Fc₁ R.n₁) - + val (R.Fc₁ 0))
      bound = R.perturbation-bound (+ w) perturbation-Lip
