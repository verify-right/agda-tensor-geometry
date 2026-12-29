{-# OPTIONS --safe --without-K #-}
-- Support clauses of the finite pin table (R12-GLN-CAMPAIGN §3, "Pin D first").
--
-- Fix a cost relation R with saturation H.  A class is unbounded if H x r for every rational r.
--   `rule-bound`        a rule valid in H and premises H (yᵢ) (sᵢ + t) give every lower bound
--                       lx of the target lx ≤ r + t.
--   `active-rule`       a bounded target of a rule has a bounded premise class: if every yᵢ is
--                       unbounded, take t below lx - r (any rational is allowed).
--   `sum-unbounded`     x unbounded and y with an available cost give x ∙ y unbounded.
--   `sum-bounded`       x, y bounded and y pinned give x ∙ y bounded (a lower bound is sx + sy).
-- Only ¬¬ monad, negation introduction and decidable ≤ on ℚ are used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostActive {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥)
open import Data.Rational.Base using (ℚ; _+_; _*_; -_; 1ℚ; _≤_; _<_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; <⇒≤; ≤⇒≯; ≤-<-trans; <-≤-trans; +-monoʳ-<; +-identityʳ; positive⁻¹)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym)

open CommutativeMonoid M using (Carrier; _∙_; ε; identityʳ; sym; ∙-cong; refl)
open Saturation M R
open CostRelation R using (C)
open import Algebra.CostSatLift M R using (ValidH)

Unbounded : Carrier → Set p
Unbounded x = ∀ r → H x r

pred< : ∀ a → a + - 1ℚ < a
pred< a = <-≤-trans (≤-<-trans (≤-reflexive (≡-sym (+-identityʳ _))) (+-monoʳ-< (a + - 1ℚ) (positive⁻¹ 1ℚ))) (≤-reflexive (e a))
  where e : ∀ a → (a + - 1ℚ) + 1ℚ ≡ a
        e = solve-∀

rule-bound : ∀ {k x r lx t} {ys : Fin k → Carrier} {ss : Fin k → ℚ} → ValidH x r ys ss
           → (∀ i → H (ys i) (ss i + t)) → LowerBound x lx → lx ≤ r + t
rule-bound {x = x} {r} {lx} {t} {ys} {ss} v prem lb =
  lb _ (H-cong {x ∙ ε} {x} {r + t} (identityʳ x)
         (v ε t (λ i → H-cong {ys i} {ys i ∙ ε} {ss i + t} (sym (identityʳ (ys i))) (prem i))))

active-rule : ∀ {k x r lx} {ys : Fin k → Carrier} {ss : Fin k → ℚ} → ValidH x r ys ss
            → LowerBound x lx → (∀ i → Unbounded (ys i)) → ⊥
active-rule {k} {x} {r} {lx} {ys} {ss} v lb un =
  ≤⇒≯ (rule-bound {x = x} {r} {lx} {t} {ys} {ss} v (λ i → un i (ss i + t)) lb) lt
  where
    t : ℚ
    t = (lx + - r) + - 1ℚ
    e : ∀ lx r → r + ((lx + - r) + - 1ℚ) ≡ lx + - 1ℚ
    e = solve-∀
    lt : r + t < lx
    lt = ≤-<-trans (≤-reflexive (e lx r)) (pred< lx)

-- x unbounded and y with an available cost: x ∙ y unbounded.
sum-unbounded : ∀ {x y u} → Unbounded x → C y u → Unbounded (x ∙ y)
sum-unbounded {x} {y} {u} un cy r =
  H-up {x ∙ y} {(r + - u) + u} {r} (H-add {x} {y} {r + - u} {u} (un (r + - u)) (C⇒H {y} cy)) (≤-reflexive (e r u))
  where e : ∀ r u → (r + - u) + u ≡ r
        e = solve-∀

-- x, y bounded below, y pinned: x ∙ y is bounded below by sx + sy.
sum-bounded : ∀ {x y sx sy} → LowerBound x sx → Pinned y → LowerBound y sy → Unbounded (x ∙ y) → ⊥
sum-bounded {x} {y} {sx} {sy} lbx py lby un =
  ≤⇒≯ (lbx _ (py sy lby {x} {(sx + - 1ℚ) + sy} {sx + - 1ℚ} ≤-refl (un ((sx + - 1ℚ) + sy)))) lt
  where
    lt : sx + - 1ℚ < sx
    lt = pred< sx
