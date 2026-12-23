{-# OPTIONS --safe --without-K #-}
-- Checking Farkas infeasibility certificates and weak-duality optimality
-- certificates for finite systems of rational linear inequalities.
--
-- A row is an inequality  f x ≤ b  on points x of any type P, with a
-- multiplier y ≥ 0.  Put  Σ y f  (pointwise) and  Σ y b  .
--
--   farkas-sound   If  Σ y f = 0  and  Σ y b < 0  then no x satisfies all rows.
--   weak-duality   If  Σ y f = c  then every feasible x has  c x ≤ Σ y b.
--   optimal        If moreover a feasible x* has  c x* = Σ y b,  then x* maximises c.
--
-- These are the easy ("soundness") directions of Farkas' lemma and of LP
-- duality: a certificate is checked by finite rational arithmetic.  The hard
-- direction (completeness: an infeasible system has a certificate) is not
-- proved here.  Cf. Allamigeon and Katz, "A formalization of the Farkas
-- lemma / certified LP", Cor. 2.
module Arithmetic.FarkasCertificate where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

module _ {P : Set} where

  record Row : Set where
    constructor row
    field
      f : P → ℚ
      b : ℚ
      y : ℚ
      y≥0 : 0ℚ ≤ y
  open Row

  Feasible : List Row → P → Set
  Feasible rs x = All (λ r → f r x ≤ b r) rs

  -- Σ yᵢ fᵢ (x)  and  Σ yᵢ bᵢ
  comb : List Row → P → ℚ
  comb [] x = 0ℚ
  comb (r ∷ rs) x = y r * f r x + comb rs x

  rhs : List Row → ℚ
  rhs [] = 0ℚ
  rhs (r ∷ rs) = y r * b r + rhs rs

  comb≤rhs : ∀ rs x → Feasible rs x → comb rs x ≤ rhs rs
  comb≤rhs [] x [] = Q.≤-refl
  comb≤rhs (r ∷ rs) x (h ∷ hs) =
    Q.+-mono-≤ (Q.*-monoˡ-≤-nonNeg (y r) {{nonNegative (y≥0 r)}} h) (comb≤rhs rs x hs)

  -- Theorem. A certificate of infeasibility is sound.
  farkas-sound : ∀ rs → (∀ x → comb rs x ≡ 0ℚ) → rhs rs < 0ℚ → ∀ x → Feasible rs x → ⊥
  farkas-sound rs z neg x feas =
    Q.<-irrefl refl (Q.≤-<-trans (Q.≤-trans (Q.≤-reflexive (sym (z x))) (comb≤rhs rs x feas)) neg)

  -- Theorem. Weak duality.
  weak-duality : ∀ rs (c : P → ℚ) → (∀ x → comb rs x ≡ c x) → ∀ x → Feasible rs x → c x ≤ rhs rs
  weak-duality rs c eq x feas = Q.≤-trans (Q.≤-reflexive (sym (eq x))) (comb≤rhs rs x feas)

  -- Theorem. A matching feasible point is optimal.
  optimal : ∀ rs (c : P → ℚ) → (∀ x → comb rs x ≡ c x) → ∀ x* → Feasible rs x* → c x* ≡ rhs rs →
    ∀ x → Feasible rs x → c x ≤ c x*
  optimal rs c eq x* _ opt x feas = Q.≤-trans (weak-duality rs c eq x feas) (Q.≤-reflexive (sym opt))
