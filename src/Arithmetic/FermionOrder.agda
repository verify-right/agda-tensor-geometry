{-# OPTIONS --safe --without-K #-}
-- The multiplier degree of two fields is fixed by their energies.
--
-- The doubled energy of a state x is 2·(Σ of its modes) + |x| (`energy-parity`: each
-- occupied mode p contributes 2p + 1). Hence for states i, j with |i| = |j| > 0 the sum
-- E i + E j is even and, with L = order (E i) (E j) = (E i + E j)/2 − 1,
--
--   2 L + 2 = E i + E j      (`two-mul-order-add`).
--
-- This is the hypothesis `hL` of `Arithmetic.FermionCoeffSupercomm.coeff-supercomm`.
--
-- Source: Lean `Fermion.order` (FermionFactor.lean) and `Fermion.two_mul_order_add`
-- (FermionBalanced.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionBalanced.lean
-- Differences from the Lean: the Lean weight S = Σ_{i∈S}(2i+1) is `energy`; the hypothesis
-- `i.Nonempty` is `0 < |i|`; the conclusion is stated in ℤ as in `coeff-supercomm`.
module Arithmetic.FermionOrder where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _/_; _<_)
open import Data.Nat.DivMod using (m*n/n≡m)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Data.Product.Base using (∃; _,_)
import Data.Integer.Base as ℤ
open ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (weightFrom; energy)

-- Lean `order`.
order : ℕ → ℕ → ℕ
order w v = (w + v) / 2 ∸ 1

energy-parity : ∀ {m} p (x : State m) → ∃ λ q → weightFrom p x ≡ 2 * q + degree x
energy-parity p []          = 0 , refl
energy-parity p (false ∷ x) = energy-parity (suc p) x
energy-parity p (true ∷ x) with energy-parity (suc p) x
... | q , e = p + q , trans (cong (λ t → 2 * p + 1 + t) e) (solve 3 (λ p q d → con 2 :* p :+ con 1 :+ (con 2 :* q :+ d) := con 2 :* (p :+ q) :+ (con 1 :+ d)) refl p q (degree x))
  where open +-*-Solver

private
  nat-order : ∀ q1 q2 d0 → 2 * order (2 * q1 + suc d0) (2 * q2 + suc d0) + 2 ≡ (2 * q1 + suc d0) + (2 * q2 + suc d0)
  nat-order q1 q2 d0 = trans (cong (λ t → 2 * (t ∸ 1) + 2) half) (solve 3
      (λ a b c → con 2 :* (a :+ b :+ c) :+ con 2 := con 2 :* a :+ (con 1 :+ c) :+ (con 2 :* b :+ (con 1 :+ c))) refl q1 q2 d0)
    where
      open +-*-Solver
      sum≡ : (2 * q1 + suc d0) + (2 * q2 + suc d0) ≡ suc (q1 + q2 + d0) * 2
      sum≡ = solve 3 (λ a b c → con 2 :* a :+ (con 1 :+ c) :+ (con 2 :* b :+ (con 1 :+ c)) := (con 1 :+ (a :+ b :+ c)) :* con 2) refl q1 q2 d0
      half : ((2 * q1 + suc d0) + (2 * q2 + suc d0)) / 2 ≡ suc (q1 + q2 + d0)
      half = trans (cong (_/ 2) sum≡) (m*n/n≡m (suc (q1 + q2 + d0)) 2)

  nat-two-mul : ∀ a b q1 q2 d0 → a ≡ 2 * q1 + suc d0 → b ≡ 2 * q2 + suc d0 → 2 * order a b + 2 ≡ a + b
  nat-two-mul a b q1 q2 d0 refl refl = nat-order q1 q2 d0

  pos-split : ∀ d → 0 < d → ∃ λ d0 → d ≡ suc d0
  pos-split (suc d0) _ = d0 , refl

-- Lean `two_mul_order_add`.
two-mul-order-add : ∀ {m} (i j : State m) → degree i ≡ degree j → 0 < degree i →
  (+ 2) ℤ.* + order (energy i) (energy j) ℤ.+ (+ 2) ≡ + energy i ℤ.+ + energy j
two-mul-order-add i j hd pos with energy-parity 0 i | energy-parity 0 j | pos-split (degree i) pos
... | q1 , e1 | q2 , e2 | d0 , di = trans (cong₂ ℤ._+_ (sym (ℤP.pos-* 2 (order (energy i) (energy j)))) refl)
  (trans (sym (ℤP.pos-+ (2 * order (energy i) (energy j)) 2))
    (trans (cong +_ (nat-two-mul (energy i) (energy j) q1 q2 d0
      (trans e1 (cong (λ t → 2 * q1 + t) di)) (trans e2 (cong (λ t → 2 * q2 + t) (trans (sym hd) di)))))
      (ℤP.pos-+ (energy i) (energy j))))
