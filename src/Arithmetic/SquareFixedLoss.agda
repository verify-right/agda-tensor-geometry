{-# OPTIONS --safe --without-K #-}
-- Removal of one additive wire charge from a repeated comparison.
--
-- LinearOverhead.Archimedean is the comparison used here, the same field
-- consumed by Arithmetic.FarPointSqueeze. It is not proved again. L n is the
-- charge for an alphabet of n + 1 letters, as in LinearOverhead.Grouping.
-- Four letters therefore cost L 3, and an alphabet of q letters costs
-- L (q ∸ 1).
--
-- Grouping splits a product bound. For m ≥ 1,
--   L (4 · qᵐ ∸ 1) ≤ L 3 ∙ (m × L (q ∸ 1)).
-- A hypothesis
--   (suc i × output) ≤ (suc i × input) ∙ L (4 · q^(suc i) ∸ 1)
-- for every i therefore rewrites to
--   (suc i × output) ≤ (suc i × (input ∙ L (q ∸ 1))) ∙ L 3.
-- One call to Archimedean gives output ≤ input ∙ L (q ∸ 1). The factor
-- L (q ∸ 1) remains. Nothing here concludes output ≤ input.
--
-- Eto, Theorem 7.8, the constant four-wire charge.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.SquareFixedLoss {c e o}
  (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Algebra.Properties.CommutativeMonoid.Mult commutativeMonoid
  using (_×_; ×-distrib-+)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _*_; _^_; s≤s; z≤n)
  renaming (_≤_ to _≤ⁿ_)
open import Data.Nat.Base using (NonZero)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong; subst)
open import Arithmetic.LinearOverhead commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)

private
  suc-∸1 : ∀ n → .{{_ : NonZero n}} → suc (n ∸ 1) ≡ n
  suc-∸1 (suc n) = PE.refl

  -- suc (a·b ∸ 1) ≤ (1 + (a ∸ 1)) · (1 + (b ∸ 1)), with equality when both are positive.
  pred-mul : ∀ a b → suc ((a * b) ∸ 1) ≤ⁿ suc (a ∸ 1) * suc (b ∸ 1)
  pred-mul zero b = s≤s z≤n
  pred-mul (suc a) zero rewrite NP.*-zeroʳ (suc a) = s≤s z≤n
  pred-mul (suc a) (suc b) =
    NP.≤-reflexive (suc-∸1 (suc a * suc b) {{NP.m*n≢0 (suc a) (suc b)}})

module Wires (L : ℕ → Carrier) (group : Grouping L) where

  private
    id≤ : ∀ {x} → x ≤ x
    id≤ = ≤-reflexive refl

  -- One q-letter alphabet, repeated m + 1 times, bounds the charge of q^(m+1) letters.
  power-charge : ∀ q m → L (q ^ suc m ∸ 1) ≤ (suc m × L (q ∸ 1))
  power-charge q zero =
    subst (λ n → L n ≤ (suc zero × L (q ∸ 1)))
      (PE.sym (cong (_∸ 1) (NP.*-identityʳ q)))
      (≤-reflexive (sym (identityʳ (L (q ∸ 1)))))
  power-charge q (suc m) = ≤-trans
    (group (q ∸ 1) (q ^ suc m ∸ 1) (pred-mul q (q ^ suc m)))
    (∙-mono id≤ (power-charge q m))

  -- Four copies of a q^m alphabet, for m ≥ 1.
  four : ∀ q m → L (4 * (q ^ suc m) ∸ 1) ≤ (L 3 ∙ (suc m × L (q ∸ 1)))
  four q m = ≤-trans
    (group 3 (q ^ suc m ∸ 1) (pred-mul 4 (q ^ suc m)))
    (∙-mono id≤ (power-charge q m))

  -- The additive error that remains is one q-letter charge, not zero.
  fixed-loss : Archimedean → ∀ q output input →
    (∀ i → (suc i × output) ≤ ((suc i × input) ∙ L (4 * (q ^ suc i) ∸ 1))) →
    output ≤ (input ∙ L (q ∸ 1))
  fixed-loss arch q output input bound = arch output (input ∙ L (q ∸ 1)) (L 3) step
    where
    Lq = L (q ∸ 1)
    step : ∀ i → (suc i × output) ≤ ((suc i × (input ∙ Lq)) ∙ L 3)
    step i = ≤-trans (bound i) (≤-trans (∙-mono id≤ (four q i)) (≤-reflexive rearrange))
      where
      rearrange : ((suc i × input) ∙ (L 3 ∙ (suc i × Lq)))
        ≈ ((suc i × (input ∙ Lq)) ∙ L 3)
      rearrange =
        trans (∙-cong refl (comm (L 3) (suc i × Lq)))
        (trans (sym (assoc (suc i × input) (suc i × Lq) (L 3)))
          (∙-cong (sym (×-distrib-+ input Lq (suc i))) refl))
