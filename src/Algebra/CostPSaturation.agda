{-# OPTIONS --safe --without-K #-}
-- P-saturation of a saturated cost relation (finite pinning by rational cuts).
--
-- Fix a.  A P-witness for (x , r) is a number n of catalyst copies of a and a lower bound s
-- of a with H (x ∙ aⁿ) (r + n s).  This module synchronises witnesses to a larger catalyst
-- count, paying for the added copies of a at an available price u close to the lower bound.
-- Only the ¬¬ monad is used.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation
open import Level using () renaming (_⊔_ to _⊔ˡ_)

module Algebra.CostPSaturation {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; _+_; _*_; 0ℚ; 1ℚ; NonNegative; _≤_)
open import Data.Rational.Properties using (nonNeg+nonNeg⇒nonNeg; ≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-monoˡ-≤-nonNeg; +-assoc; +-identityˡ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (sym to ≡-sym; trans to ≡-trans)

open CommutativeMonoid M
open Saturation M R

private
  nq : ℕ → ℚ
  nq = natQ M

  nq-nn : ∀ n → NonNegative (nq n)
  nq-nn zero = _
  nq-nn (suc n) = nonNeg+nonNeg⇒nonNeg 1ℚ {{_}} (nq n) {{nq-nn n}}

  nq-add : ∀ m k → nq (m ℕ.+ k) ≡ nq m + nq k
  nq-add zero k = ≡-sym (+-identityˡ (nq k))
  nq-add (suc m) k = ≡-trans (cong (1ℚ +_) (nq-add m k)) (≡-sym (+-assoc 1ℚ (nq m) (nq k)))

  zero-mul : ∀ u → 0ℚ ≡ 0ℚ * u
  zero-mul = solve-∀

  suc-mul : ∀ q u → (1ℚ + q) * u ≡ u + q * u
  suc-mul = solve-∀

-- Powers aⁿ (the zeroth power is the unit).
npow : ℕ → Carrier → Carrier
npow zero x = ε
npow (suc k) x = x ∙ npow k x

npow-add : ∀ m k x → npow (m ℕ.+ k) x ≈ npow m x ∙ npow k x
npow-add zero k x = sym (identityˡ _)
npow-add (suc m) k x = trans (∙-cong refl (npow-add m k x)) (sym (assoc x _ _))

H-npow : ∀ {x u} k → H x u → H (npow k x) (nq k * u)
H-npow {x} {u} zero hx = H-up {ε} {0ℚ} {0ℚ * u} H-unit (≤-reflexive (zero-mul u))
H-npow {x} {u} (suc k) hx =
  H-up {x ∙ npow k x} {u + nq k * u} {nq (suc k) * u} (H-add {x} {npow k x} {u} {nq k * u} hx (H-npow k hx))
       (≤-reflexive (≡-sym (suc-mul (nq k) u)))

-- A P-witness for a at (x , r).
record Wit (a x : Carrier) (r : ℚ) : Set (c ⊔ˡ p) where
  constructor wit
  field
    n : ℕ
    s : ℚ
    lb : LowerBound a s
    h : H (x ∙ npow n a) (r + nq n * s)

open Wit

private
  sync-ineq : ∀ r n k s s' u wd → s ≤ s' → u ≤ s' + wd →
    (r + nq n * s) + nq k * u ≤ (r + nq k * wd) + nq (n ℕ.+ k) * s'
  sync-ineq r n k s s' u wd s≤ u≤ =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {r}) (*-monoˡ-≤-nonNeg (nq n) {{nq-nn n}} s≤))
                      (*-monoˡ-≤-nonNeg (nq k) {{nq-nn k}} u≤))
            (≤-reflexive (≡-trans (eq r (nq n) (nq k) s' wd) (cong (λ z → (r + nq k * wd) + z * s') (≡-sym (nq-add n k)))))
    where
      eq : ∀ r qn qk s' wd → (r + qn * s') + qk * (s' + wd) ≡ (r + qk * wd) + (qn + qk) * s'
      eq = solve-∀

-- Synchronisation: add k copies of a, each priced at an available u ≤ s' + wd, where s' ≥ s
-- is another lower bound.  The new witness has count n + k and lower bound s'; the price
-- of the extra copies enters the offset as k wd.
sync : ∀ {a x r} (W : Wit a x r) k {s' u wd} → LowerBound a s' → s W ≤ s' →
       H a u → u ≤ s' + wd → Wit a x (r + nq k * wd)
sync {a} {x} {r} W k {s'} {u} {wd} lb' s≤ hu u≤ =
  wit (n W ℕ.+ k) s' lb'
    (H-up {x ∙ npow (n W ℕ.+ k) a} {(r + nq (n W) * s W) + nq k * u} {(r + nq k * wd) + nq (n W ℕ.+ k) * s'}
      (H-cong {(x ∙ npow (n W) a) ∙ npow k a} {x ∙ npow (n W ℕ.+ k) a} {(r + nq (n W) * s W) + nq k * u}
         (trans (assoc x _ _) (∙-cong refl (sym (npow-add (n W) k a))))
         (H-add {x ∙ npow (n W) a} {npow k a} {r + nq (n W) * s W} {nq k * u} (h W) (H-npow {a} {u} k hu)))
      (sync-ineq r (n W) k (s W) s' u wd s≤ u≤))
