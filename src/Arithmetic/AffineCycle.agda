{-# OPTIONS --safe --without-K #-}
-- Fixed points of an affine map along one permutation cycle.
--
-- On the cycle of positions 0, 1, …, m (next p = p + 1, next m = 0) the affine map α x = P x + u of Cornut's finite
-- apartment model, with P the cyclic shift and u = v − w, has the fixed-point equation
--     x p = x (next p) + u p       for p ≤ m.
--   `solve`        If Σ_{p ≤ m} u p = 0 then x p = − Σ_{j<p} u j is a fixed point.
--   `obstruction`  Any fixed point forces Σ_{p ≤ m} u p = 0 (the cycle sum is the only obstruction).
--   `translate`    Two fixed points differ by a constant, so the solution set is a translate of the constants.
-- A general permutation is a disjoint union of cycles, so a fixed point exists exactly when every cycle sum vanishes
-- and the solutions are translates of the cycle-constant vectors.  This is the permutation-coordinate computation
-- only; it does not involve Frobenius descent and proves nothing about the converse to Mazur's inequality.
module Arithmetic.AffineCycle where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; _+_; _-_; -_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.PairingMonotone using (Σ<)

next : ℕ → ℕ → ℕ
next m p with p NP.≟ m
... | yes _ = 0
... | no _ = suc p

Fixed : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Set
Fixed m u x = ∀ p → p ≤ m → x p ≡ x (next m p) + u p

next-suc : ∀ m p → p ≢ m → next m p ≡ suc p
next-suc m p ne with p NP.≟ m
... | yes e = ⊥-elim (ne e)
... | no _ = PE.refl

next-end : ∀ m → next m m ≡ 0
next-end m with m NP.≟ m
... | yes _ = PE.refl
... | no ne = ⊥-elim (ne PE.refl)

private
  <⇒≢ : ∀ {p m} → suc p ≤ m → p ≢ m
  <⇒≢ {p} {m} lt e = NP.1+n≰n (NP.≤-trans lt (NP.≤-reflexive (PE.sym e)))

  step₁ : ∀ s a → - s ≡ - (s + a) + a
  step₁ = solve-∀

  step₂ : ∀ s a → s + a ≡ 0ℤ → - s ≡ 0ℤ + a
  step₂ s a e = PE.trans (r1 s) (PE.trans (PE.cong (λ t → t - s) (PE.sym e)) (r2 s a))
    where r1 : ∀ s → - s ≡ 0ℤ - s
          r1 = solve-∀
          r2 : ∀ s a → (s + a) - s ≡ 0ℤ + a
          r2 = solve-∀

  ring-tele : ∀ x0 xq a → x0 - xq ≡ (x0 - (xq + a)) + a
  ring-tele = solve-∀

  ring-zero : ∀ x0 a → (x0 - (x0 + a)) + a ≡ 0ℤ
  ring-zero = solve-∀

  ring-diff : ∀ xs ys a → xs - ys ≡ (xs + a) - (ys + a)
  ring-diff = solve-∀

  step-eq : ∀ m p → suc p ≤ m → next m p ≡ suc p
  step-eq m p lt = next-suc m p (<⇒≢ lt)

solve : ∀ m u → Σ< (suc m) u ≡ 0ℤ → Fixed m u (λ p → - Σ< p u)
solve m u tot p le = go (p NP.≟ m)
  where
  go : Dec (p ≡ m) → - Σ< p u ≡ - Σ< (next m p) u + u p
  go (no ne) = PE.trans (step₁ (Σ< p u) (u p))
                 (PE.cong (λ q → - Σ< q u + u p) (PE.sym (next-suc m p ne)))
  go (yes e) = PE.subst (λ r → - Σ< r u ≡ - Σ< (next m r) u + u r) (PE.sym e)
                 (PE.trans (step₂ (Σ< m u) (u m) tot)
                    (PE.cong (λ q → - Σ< q u + u m) (PE.sym (next-end m))))

module _ (m : ℕ) (u : ℕ → ℤ) where

  tele : ∀ x → Fixed m u x → ∀ p → p ≤ m → x 0 - x p ≡ Σ< p u
  tele x fx zero le = ZP.+-inverseʳ (x 0)
  tele x fx (suc p) le =
    PE.trans (ring-tele (x 0) (x (suc p)) (u p))
      (PE.trans (PE.cong (λ t → (x 0 - t) + u p) (PE.sym e))
                (PE.cong (λ t → t + u p) (tele x fx p (NP.<⇒≤ le))))
    where e : x p ≡ x (suc p) + u p
          e = PE.trans (fx p (NP.<⇒≤ le)) (PE.cong (λ q → x q + u p) (step-eq m p le))

  obstruction : ∀ x → Fixed m u x → Σ< (suc m) u ≡ 0ℤ
  obstruction x fx =
    PE.trans (PE.cong (λ t → t + u m) (PE.sym (tele x fx m NP.≤-refl)))
      (PE.trans (PE.cong (λ t → (x 0 - t) + u m) e) (ring-zero (x 0) (u m)))
    where e : x m ≡ x 0 + u m
          e = PE.trans (fx m NP.≤-refl) (PE.cong (λ q → x q + u m) (next-end m))

  translate : ∀ x y → Fixed m u x → Fixed m u y → ∀ p → p ≤ m → x p - y p ≡ x 0 - y 0
  translate x y fx fy zero le = PE.refl
  translate x y fx fy (suc p) le =
    PE.trans (ring-diff (x (suc p)) (y (suc p)) (u p))
      (PE.trans (PE.cong₂ (λ s t → s - t) (PE.sym ex) (PE.sym ey)) (translate x y fx fy p (NP.<⇒≤ le)))
    where ex : x p ≡ x (suc p) + u p
          ex = PE.trans (fx p (NP.<⇒≤ le)) (PE.cong (λ q → x q + u p) (step-eq m p le))
          ey : y p ≡ y (suc p) + u p
          ey = PE.trans (fy p (NP.<⇒≤ le)) (PE.cong (λ q → y q + u p) (step-eq m p le))
