{-# OPTIONS --safe --without-K #-}
-- Buffer elimination: a polynomial certificate  H·U + Z ≳ H·V + Z + d  with d ≥ 1 turns into a
-- catalyst K with 1 ≲ K and V·K ≲ U·K, without cancelling Z.  The strategy repeats the certificate
-- n times, replacing one copy of A + Z at a time, and then absorbs Z and V into the multiple of
-- the certificate using the bounds Z ≲ z and V ≲ v, with n = z·v.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (turn the root certificate into a restriction).
module Algebra.PolyCertBuffer where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.AsymptoticComparison using (natCast-*; natCast-+)
open import Relation.Binary.Core using (Rel)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_)
         (zero-least : ∀ a → CommutativeSemiring.0# R ≲ a) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Algebra.Solver.CommutativeMonoid +-commutativeMonoid using (solve; _⊕_; id; _⊜_)

  -- helper: x ≲ y from an equation on either side
  _≈≲⟨_⟩_ : ∀ x {y z} → x ≈ y → y ≲ z → x ≲ z
  x ≈≲⟨ e ⟩ p = ≲-trans (≲-reflexive e) p
  _≲≈⟨_⟩_ : ∀ x {y z} → x ≲ y → y ≈ z → x ≲ z
  x ≲≈⟨ p ⟩ e = ≲-trans p (≲-reflexive e)
  _≲⟨_⟩_ : ∀ x {y z} → x ≲ y → y ≲ z → x ≲ z
  x ≲⟨ p ⟩ q = ≲-trans p q
  infixr 2 _≈≲⟨_⟩_ _≲≈⟨_⟩_ _≲⟨_⟩_
  _■ : ∀ x → x ≲ x
  x ■ = ≲-refl
  infix 3 _■

  suc-scale : ∀ n x → nat (suc n) * x ≈ x + nat n * x
  suc-scale n x = trans (distribʳ x 1# (nat n)) (+-cong (*-identityˡ x) refl)

  -- n-fold iteration of  (B + Z) + d ≲ A + Z
  iterate : ∀ {A B Z dd} → ((B + Z) + dd) ≲ (A + Z) →
            ∀ n → ((nat n * B + Z) + nat n * dd) ≲ (nat n * A + Z)
  iterate {A} {B} {Z} {dd} step zero =
    ≲-reflexive (trans (+-cong (+-cong (zeroˡ B) refl) (zeroˡ dd))
                  (trans (+-cong (+-identityˡ Z) refl)
                    (trans (+-identityʳ Z)
                      (trans (sym (+-identityˡ Z)) (+-cong (sym (zeroˡ A)) refl)))))
  iterate {A} {B} {Z} {dd} step (suc n) =
    ≲-trans (≲-reflexive e₁)
      (≲-trans (add-mono (≲-refl {B + dd}) (iterate step n))
        (≲-trans (≲-reflexive e₂)
          (≲-trans (add-mono (≲-refl {nat n * A}) step) (≲-reflexive e₃))))
    where
      X = nat n * B
      Y = nat n * dd
      e₁ : ((nat (suc n) * B + Z) + nat (suc n) * dd) ≈ ((B + dd) + ((X + Z) + Y))
      e₁ = trans (+-cong (+-cong (suc-scale n B) refl) (suc-scale n dd))
                 (solve 5 (λ b x z dd y → ((b ⊕ x) ⊕ z) ⊕ (dd ⊕ y) ⊜ (b ⊕ dd) ⊕ ((x ⊕ z) ⊕ y)) refl B X Z dd Y)
      e₂ : ((B + dd) + (nat n * A + Z)) ≈ (nat n * A + ((B + Z) + dd))
      e₂ = solve 4 (λ b dd a z → (b ⊕ dd) ⊕ (a ⊕ z) ⊜ a ⊕ ((b ⊕ z) ⊕ dd)) refl B dd (nat n * A) Z
      e₃ : (nat n * A + (A + Z)) ≈ (nat (suc n) * A + Z)
      e₃ = trans (sym (+-assoc (nat n * A) A Z))
                 (+-cong (trans (+-comm (nat n * A) A) (sym (suc-scale n A))) refl)

  private
    mul-swap : ∀ x a h → x * (a * h) ≈ a * (h * x)
    mul-swap x a h = trans (*-comm x (a * h)) (*-assoc a h x)

    scale-one : ∀ m → nat m ≲ (nat m * 1#)
    scale-one m = ≲-reflexive (sym (*-identityʳ (nat m)))

  -- Buffer elimination.  The certificate  (H·V + Z) + d ≲ H·U + Z  with d = suc d′, 1 ≲ U,
  -- Z ≲ z, V ≲ v yields K = n·H + z (n = z·v) with 1 ≲ K and V·K ≲ U·K.
  module _ (H U V Z : Carrier) (z v d′ : ℕ)
           (U≥1 : 1# ≲ U) (Z≤z : Z ≲ nat z) (V≤v : V ≲ nat v)
           (cert : (((H * V) + Z) + nat (suc d′)) ≲ ((H * U) + Z)) where

    catalyst : Carrier
    catalyst = nat (z ℕ.* v) * H + nat z

    private
      n = z ℕ.* v
      dd = nat (suc d′)
      one≲dd : 1# ≲ dd
      one≲dd = 1# ≈≲⟨ sym (+-identityʳ 1#) ⟩ add-mono (≲-refl {1#}) (zero-least (nat d′))
      scale-K : ∀ x → x * catalyst ≈ (nat n * (H * x)) + (nat z * x)
      scale-K x = trans (distribˡ x (nat n * H) (nat z))
                        (+-cong (mul-swap x (nat n) H) (*-comm x (nat z)))
      w : (nat z * V) ≲ (Z + nat n * dd)
      w = nat z * V ≲⟨ mul-mono (≲-refl {nat z}) V≤v ⟩
          nat z * nat v ≈≲⟨ sym (natCast-* R z v) ⟩
          nat n ≲⟨ scale-one n ⟩
          nat n * 1# ≲⟨ mul-mono (≲-refl {nat n}) one≲dd ⟩
          nat n * dd ≈≲⟨ sym (+-identityˡ (nat n * dd)) ⟩
          add-mono (zero-least Z) (≲-refl {nat n * dd})
      u : Z ≲ (nat z * U)
      u = Z ≲⟨ Z≤z ⟩ nat z ≲⟨ scale-one z ⟩ mul-mono (≲-refl {nat z}) U≥1

    catalyst-lower : 1 ℕ.≤ z → 1# ≲ catalyst
    catalyst-lower 1≤z =
      1# ≈≲⟨ sym (+-identityʳ 1#) ⟩
      nat 1 ≲⟨ natCast-monotone 1≤z ⟩
      nat z ≈≲⟨ sym (+-identityˡ (nat z)) ⟩
      add-mono (zero-least (nat n * H)) (≲-refl {nat z})

    catalyst-upper : ∀ {h} → H ≲ nat h → catalyst ≲ nat (n ℕ.* h ℕ.+ z)
    catalyst-upper {h} H≤h =
      catalyst ≲⟨ add-mono (mul-mono (≲-refl {nat n}) H≤h) (≲-refl {nat z}) ⟩
      nat n * nat h + nat z ≈≲⟨ sym (+-cong (natCast-* R n h) refl) ⟩
      nat (n ℕ.* h) + nat z ≈≲⟨ sym (natCast-+ R (n ℕ.* h) z) ⟩
      nat (n ℕ.* h ℕ.+ z) ■

    -- V·K ≲ U·K
    catalyst-works : (V * catalyst) ≲ (U * catalyst)
    catalyst-works =
      V * catalyst ≈≲⟨ scale-K V ⟩
      (nat n * (H * V)) + (nat z * V) ≲⟨ add-mono (≲-refl {nat n * (H * V)}) w ⟩
      (nat n * (H * V)) + (Z + nat n * dd) ≈≲⟨ sym (+-assoc (nat n * (H * V)) Z (nat n * dd)) ⟩
      ((nat n * (H * V)) + Z) + nat n * dd ≲⟨ iterate cert n ⟩
      (nat n * (H * U)) + Z ≲⟨ add-mono (≲-refl {nat n * (H * U)}) u ⟩
      (nat n * (H * U)) + (nat z * U) ≈≲⟨ sym (scale-K U) ⟩
      U * catalyst ■
