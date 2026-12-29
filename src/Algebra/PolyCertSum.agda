{-# OPTIONS --safe --without-K #-}
-- Sum of one-factor upper gaps from `Algebra.PolyCertLeaf`.
--
-- On a commutative ring, with variables `xv` and a bound `M`, `factor⁺` places
--   nat h · nat (Mⁿ) − (xᵢ − nat t) · W
-- in the cone when `W` is a product of `n` factors and the cell row
-- nat (t + h) − xᵢ is present.  For a list of such gaps, induction with
-- `Cone.add` and the ring identity
--   (A − X) + (B − Y) ≈ (A + B) − (X + Y)
-- places
--   nat (Σ h · Mⁿ) − Σ (xᵢ − nat t) · W
-- in the cone.  `nat h · nat (Mⁿ) ≈ nat (h · Mⁿ)`, so the constants are natural
-- numbers before they are added.  Each summand is an application of `factor⁺`.
-- The one-factor replacement is not reproved.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (sum of one-factor gaps).
module Algebra.PolyCertSum where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Algebra.PolyCertCone using (Cone; add; resp; zero-cone)
open import Algebra.PolyCertLeaf using (Prod; factor⁺)
open import Algebra.StrassenPreorder using (natCast)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Level using (_⊔_)

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set}
         (xv : I → CommutativeRing.Carrier K) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (-‿anti-homo-+)
  open import Relation.Binary.Reasoning.Setoid setoid
  private
    nat = natCast commutativeSemiring
    CS = commutativeSemiring

  -0≈0 : - 0# ≈ 0#
  -0≈0 = trans (sym (+-identityʳ (- 0#))) (-‿inverseˡ 0#)

  -- (A − X) + (B − Y) ≈ (A + B) − (X + Y).
  add-sub : ∀ A X B Y → (A - X) + (B - Y) ≈ (A + B) - (X + Y)
  add-sub A X B Y = begin
    (A - X) + (B - Y)      ≈⟨ +-assoc A (- X) (B - Y) ⟩
    A + (- X + (B - Y))    ≈⟨ +-congˡ (sym (+-assoc (- X) B (- Y))) ⟩
    A + ((- X + B) - Y)    ≈⟨ +-congˡ (+-congʳ (+-comm (- X) B)) ⟩
    A + ((B - X) - Y)      ≈⟨ +-congˡ (+-assoc B (- X) (- Y)) ⟩
    A + (B + (- X + - Y))  ≈⟨ +-congˡ (+-congˡ (+-comm (- X) (- Y))) ⟩
    A + (B + (- Y + - X))  ≈⟨ +-congˡ (+-congˡ (sym (-‿anti-homo-+ X Y))) ⟩
    A + (B - (X + Y))      ≈⟨ sym (+-assoc A B (- (X + Y))) ⟩
    (A + B) - (X + Y)      ∎

  module _ {Γ : Carrier → Set (c ⊔ ℓ)} (M : ℕ)
           (upper : ∀ i → Cone K xv Γ (nat M - xv i)) where

    ConeΓ : Carrier → Set (c ⊔ ℓ)
    ConeΓ = Cone K xv Γ

    -- One `factor⁺` gap.  The natural constant is h · Mⁿ.
    data FactorGap : Set (c ⊔ ℓ) where
      gap⁺ : ∀ {W n} (i : I) (t h : ℕ)
           → ConeΓ (nat (t ℕ.+ h) - xv i)
           → Prod K xv {Γ} M upper W n
           → FactorGap

    constant : FactorGap → ℕ
    constant (gap⁺ {n = n} _ _ h _ _) = h ℕ.* (M ℕ.^ n)

    linear : FactorGap → Carrier
    linear (gap⁺ {W = W} i t _ _ _) = (xv i - nat t) * W

    constants : List FactorGap → ℕ
    constants [] = 0
    constants (s ∷ ss) = constant s ℕ.+ constants ss

    linears : List FactorGap → Carrier
    linears [] = 0#
    linears (s ∷ ss) = linear s + linears ss

    -- The cast of one `factor⁺` gap.
    summand-gap : ∀ s → ConeΓ (nat (constant s) - linear s)
    summand-gap (gap⁺ {W} {n} i t h hi p) =
      resp (cast W) (factor⁺ K xv {Γ} M upper {W} {n} i t h hi p)
      where
      cast : ∀ W′ →
        (nat h * nat (M ℕ.^ n) - (xv i - nat t) * W′) ≈
        (nat (h ℕ.* (M ℕ.^ n)) - (xv i - nat t) * W′)
      cast _ = +-congʳ (sym (natCast-* CS h (M ℕ.^ n)))

    -- nat (Σ h · Mⁿ) − Σ (xᵢ − nat t) · W.
    factor-sum-gap : ∀ ss → ConeΓ (nat (constants ss) - linears ss)
    factor-sum-gap [] = resp (sym empty) (zero-cone K xv)
      where
      empty : (nat 0 - 0#) ≈ 0#
      empty = begin
        nat 0 - 0#  ≈⟨ +-congˡ -0≈0 ⟩
        nat 0 + 0#  ≈⟨ +-identityʳ (nat 0) ⟩
        nat 0       ∎
    factor-sum-gap (s ∷ ss) =
      resp (step (constant s) (linear s) (constants ss) (linears ss))
           (add (summand-gap s) (factor-sum-gap ss))
      where
      step : ∀ a X b Y →
             ((nat a - X) + (nat b - Y)) ≈ (nat (a ℕ.+ b) - (X + Y))
      step a X b Y = begin
        (nat a - X) + (nat b - Y)  ≈⟨ add-sub (nat a) X (nat b) Y ⟩
        (nat a + nat b) - (X + Y)  ≈⟨ +-congʳ (sym (natCast-+ CS a b)) ⟩
        nat (a ℕ.+ b) - (X + Y)    ∎
