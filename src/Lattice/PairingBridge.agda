{-# OPTIONS --safe --without-K #-}
-- The ℤ-valued joint grade of `Lattice.PairingMonotone` is the cell multiplicity of `Lattice.JointGrade`.
--
-- `JointGrade` treats ascending chains in a modular ℕ-valued lattice and defines mᵢⱼ = val Z − val (X ∨ Y) ∈ ℕ with the
-- balanced identity mᵢⱼ + rᵢ,ⱼ₊₁ + rᵢ₊₁,ⱼ = rᵢ₊₁,ⱼ₊₁ + rᵢⱼ. `PairingMonotone.w` is the mixed second difference
-- rᵢⱼ − rᵢ₊₁,ⱼ − rᵢ,ⱼ₊₁ + rᵢ₊₁,ⱼ₊₁ on tables with values in ℤ. They agree on rᵢⱼ = val (Aᵢ ∧ Bⱼ) (`joint-grade-is-w`), so the
-- pairing, norm and distance of `PairingMonotone`/`PairingChain` apply to the joint grades of modular chains, in particular
-- to the nonnegativity m ≥ 0 that `JointGrade` already proves.
module Lattice.PairingBridge where

open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ₙ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂)
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Lattice.PairingMonotone using (w)
open import Lattice.JointGrade using (module Chains)

private
  from-balanced : ∀ (m a b c d : ℤ) → m + a + b ≡ c + d → d - b - a + c ≡ m
  from-balanced m a b c d e = trans (ring1 a b c d) (trans (cong (λ t → t - a - b) (sym e)) (ring2 m a b))
    where
    ring1 : ∀ a b c d → d - b - a + c ≡ (c + d) - a - b
    ring1 = solve-∀
    ring2 : ∀ m a b → (m + a + b) - a - b ≡ m
    ring2 = solve-∀

  lift : ∀ (m a b c d : ℕ) → m +ₙ a +ₙ b ≡ c +ₙ d → + m + + a + + b ≡ + c + + d
  lift m a b c d e = trans (sym (trans (ZP.pos-+ (m +ₙ a) b) (cong (_+ + b) (ZP.pos-+ m a)))) (trans (cong +_ e) (ZP.pos-+ c d))

module _ {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where
  open import Lattice.Valued L using (Valuation)
  module _ (V : Valuation) (Ch Dh : ℕ → Lattice.Carrier L)
    (Ch↑ : ∀ i → Lattice._≤_ L (Ch i) (Ch (suc i))) (Dh↑ : ∀ j → Lattice._≤_ L (Dh j) (Dh (suc j))) where
    private module C = Chains L
    joint-grade-is-w : ∀ i j → w (λ a b → + C.r V Ch Dh Ch↑ Dh↑ a b) i j ≡ + C.m V Ch Dh Ch↑ Dh↑ i j
    joint-grade-is-w i j = from-balanced (+ mm) (+ r1) (+ r2) (+ r3) (+ r4) (lift mm r1 r2 r3 r4 (C.balanced V Ch Dh Ch↑ Dh↑ i j))
      where
      mm = C.m V Ch Dh Ch↑ Dh↑ i j
      r1 = C.r V Ch Dh Ch↑ Dh↑ i (suc j)
      r2 = C.r V Ch Dh Ch↑ Dh↑ (suc i) j
      r3 = C.r V Ch Dh Ch↑ Dh↑ (suc i) (suc j)
      r4 = C.r V Ch Dh Ch↑ Dh↑ i j
