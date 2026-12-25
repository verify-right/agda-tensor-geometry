{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionDstar where

-- Theorem 8 and Corollary 4 of the C2 plan without a mode count:
--
--   `Dstar H = D (suc H) H`  (Arithmetic.FermionModeMonotone)
--
--   `crude-upper*`  : 2 · Dstar (m²) ≤ 12^m                     (m ≥ 1)
--   `sqrt-bound*`   : Dstar N ≤ 12^m                            whenever N ≤ m²
--   `cor4*`         : Dstar H ^ m ≤ (r+1)^m · Dstar (m·(m·H))   for H < (r+1)²
--
-- Each follows from the statement at n·m modes (FermionCrudeUpper,
-- FermionSuperMultiplicative) by monotonicity in the mode count: the
-- n·m modes used there number at least the modes of the target `Dstar`.

open import Arithmetic.FermionStateCount using (D; D-zero; D-mono)
open import Arithmetic.FermionModeMonotone using (Dstar; Dstar-mono; D-mono-n)
open import Arithmetic.FermionCrudeUpper using (crude-upper)
open import Arithmetic.FermionSuperMultiplicative using (cor4)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-refl; +-comm; +-monoˡ-≤; m≤m+n; *-monoʳ-≤; *-mono-≤; ^-zeroˡ; m^n>0)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

private
  -- (m+1)·m ≥ m²+1 for m ≥ 1: Dstar (m²) fits in the (m+1)·m modes.
  modes-sq : ∀ m' → suc (suc m' * suc m') ≤ suc (suc m') * suc m'
  modes-sq m' = +-monoˡ-≤ x (s≤s z≤n)
    where x = suc m' * suc m'

  -- (H+2)·m ≤ m·(m·(H+1)) + 1 for m ≥ 1.
  modes-cor : ∀ H' m' → suc (suc H') * suc m' ≤ suc (suc m' * (suc m' * suc H'))
  modes-cor H' m' = ≤-trans (m≤m+n _ (m' * m' * H' + m' * H' + m' * m')) (≤-reflexive (sym (eq H' m')))
    where
    eq : ∀ H' m' → suc (suc m' * (suc m' * suc H')) ≡ suc (suc H') * suc m' + (m' * m' * H' + m' * H' + m' * m')
    eq = solve-∀

-- Theorem 8 (cleared), no mode count.
crude-upper* : ∀ m' → 2 * Dstar (suc m' * suc m') ≤ 12 ^ suc m'
crude-upper* m' =
  ≤-trans (*-monoʳ-≤ 2 (D-mono-n (suc m' * suc m') (modes-sq m'))) (crude-upper (suc (suc m')) m')

-- D(N) ≤ 12^⌈√N⌉.
sqrt-bound* : ∀ m N → N ≤ m * m → Dstar N ≤ 12 ^ m
sqrt-bound* zero    zero    _ = ≤-reflexive (D-zero 1)
sqrt-bound* (suc m') N N≤mm =
  ≤-trans (Dstar-mono N≤mm)
    (≤-trans (m≤m+n (Dstar (suc m' * suc m')) (Dstar (suc m' * suc m') + 0))
             (crude-upper* m'))

-- Corollary 4, no mode count.
cor4* : ∀ m r H → H < suc r * suc r → Dstar H ^ m ≤ suc r ^ m * Dstar (m * (m * H))
cor4* zero    r H H< = s≤s z≤n
cor4* (suc m') r zero H< =
  ≤-trans (≤-reflexive (trans (cong (_^ suc m') (D-zero 1)) (^-zeroˡ (suc m'))))
    (*-mono-≤ (m^n>0 (suc r) (suc m')) (≤-trans (≤-reflexive (sym (D-zero 1))) (Dstar-mono {0} {suc m' * (suc m' * 0)} z≤n)))
cor4* (suc m') r (suc H') H< =
  ≤-trans (cor4 (suc m') (suc (suc H')) r (suc H') H<)
    (*-monoʳ-≤ (suc r ^ suc m') (D-mono-n (suc m' * (suc m' * suc H')) (modes-cor H' m')))
