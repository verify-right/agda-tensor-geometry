{-# OPTIONS --safe --without-K #-}

-- Lang's resolvent for a cyclic twist.
--
-- Let R be a commutative ring, θ an endomorphism of R and c ∈ R.  Put
--
--   P 0 = 1,  P (i+1) = P i * θ^i c,        Φ k x = Σ_{i<k} P i * θ^i x.
--
-- Then c * θ (P i) = P (i+1), Φ k is additive, and if the norm P k is 1 and
-- θ^k = id then c * θ (Φ k x) = Φ k x.  Taking x with Φ k x invertible gives
-- Hilbert 90: z = Φ k x satisfies c = z / θ z.  Finding such x needs
-- independence of the θ^i and is not part of this module.
--
-- Sources:
--   S. Lang, Algebra, GTM 211, Ch. VI, Thm. 10.1 (Hilbert 90, multiplicative
--     form; the proof builds this Φ).
--   Lean 4: P2mHilbert90Artin.mul_map_Phi in
--     fermats-last-theorem/P2M/Sol/S_IsArtinianRing_exists_units_eq_mul_apply_of_prod_iterate_apply_eq_one.lean
--   (direct constructive port; the Lean statement is over any commutative ring.)

open import Algebra using (CommutativeRing)
open import Data.Nat using (ℕ; zero; suc)

module Algebra.Galois.Resolvent {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Group +-group using () renaming (∙-cancelʳ to +-cancelʳ)

module _ (θ : Carrier → Carrier)
         (θ-cong : ∀ {x y} → x ≈ y → θ x ≈ θ y)
         (θ-0 : θ 0# ≈ 0#)
         (θ-1 : θ 1# ≈ 1#)
         (θ-+ : ∀ x y → θ (x + y) ≈ θ x + θ y)
         (θ-* : ∀ x y → θ (x * y) ≈ θ x * θ y)
         (a : Carrier) where

  -- iterates of θ
  θ^ : ℕ → Carrier → Carrier
  θ^ zero    x = x
  θ^ (suc i) x = θ (θ^ i x)

  P : ℕ → Carrier
  P zero    = 1#
  P (suc i) = P i * θ^ i a

  -- Φ k x = Σ_{i<k} P i * θ^i x
  Φ : ℕ → Carrier → Carrier
  Φ zero    x = 0#
  Φ (suc k) x = Φ k x + P k * θ^ k x

  -- term i of the sum
  T : ℕ → Carrier → Carrier
  T i x = P i * θ^ i x

  -- recursion for the partial products: a * θ (P i) = P (i+1)
  mul-map-P : ∀ i → a * θ (P i) ≈ P (suc i)
  mul-map-P zero = begin
    a * θ 1# ≈⟨ *-congˡ θ-1 ⟩
    a * 1#   ≈⟨ *-identityʳ a ⟩
    a        ≈⟨ sym (*-identityˡ a) ⟩
    1# * a   ∎
  mul-map-P (suc i) = begin
    a * θ (P i * θ^ i a)       ≈⟨ *-congˡ (θ-* _ _) ⟩
    a * (θ (P i) * θ^ (suc i) a) ≈⟨ sym (*-assoc _ _ _) ⟩
    (a * θ (P i)) * θ^ (suc i) a ≈⟨ *-congʳ (mul-map-P i) ⟩
    P (suc i) * θ^ (suc i) a   ∎

  -- a * θ (term i) = term (i+1)
  mul-map-T : ∀ i x → a * θ (T i x) ≈ T (suc i) x
  mul-map-T i x = begin
    a * θ (P i * θ^ i x)         ≈⟨ *-congˡ (θ-* _ _) ⟩
    a * (θ (P i) * θ^ (suc i) x) ≈⟨ sym (*-assoc _ _ _) ⟩
    (a * θ (P i)) * θ^ (suc i) x ≈⟨ *-congʳ (mul-map-P i) ⟩
    T (suc i) x                  ∎

  -- Φ is additive in x
  Φ-+ : ∀ k x y → Φ k (x + y) ≈ Φ k x + Φ k y
  Φ-+ zero x y = sym (+-identityˡ 0#)
  Φ-+ (suc k) x y = begin
    Φ k (x + y) + P k * θ^ k (x + y)
      ≈⟨ +-cong (Φ-+ k x y) (*-congˡ (θ^-+ k x y)) ⟩
    (Φ k x + Φ k y) + P k * (θ^ k x + θ^ k y)
      ≈⟨ +-cong refl (distribˡ _ _ _) ⟩
    (Φ k x + Φ k y) + (T k x + T k y)
      ≈⟨ +-interchange _ _ _ _ ⟩
    (Φ k x + T k x) + (Φ k y + T k y) ∎
    where
    θ^-+ : ∀ i u v → θ^ i (u + v) ≈ θ^ i u + θ^ i v
    θ^-+ zero u v = refl
    θ^-+ (suc i) u v = trans (θ-cong (θ^-+ i u v)) (θ-+ _ _)
    +-interchange : ∀ p q r s → (p + q) + (r + s) ≈ (p + r) + (q + s)
    +-interchange p q r s = begin
      (p + q) + (r + s) ≈⟨ +-assoc p q (r + s) ⟩
      p + (q + (r + s)) ≈⟨ +-congˡ (sym (+-assoc q r s)) ⟩
      p + ((q + r) + s) ≈⟨ +-congˡ (+-congʳ (+-comm q r)) ⟩
      p + ((r + q) + s) ≈⟨ +-congˡ (+-assoc r q s) ⟩
      p + (r + (q + s)) ≈⟨ sym (+-assoc p r (q + s)) ⟩
      (p + r) + (q + s) ∎

  -- telescoping: a θ(Φ k x) + x = Φ k x + T k x
  telescope : ∀ k x → a * θ (Φ k x) + x ≈ Φ k x + T k x
  telescope zero x = begin
    a * θ 0# + x ≈⟨ +-congʳ (trans (*-congˡ θ-0) (zeroʳ a)) ⟩
    0# + x       ≈⟨ +-congˡ (sym (*-identityˡ x)) ⟩
    0# + 1# * x  ∎
  telescope (suc k) x = begin
    a * θ (Φ k x + T k x) + x
      ≈⟨ +-congʳ (trans (*-congˡ (θ-+ _ _)) (distribˡ _ _ _)) ⟩
    (a * θ (Φ k x) + a * θ (T k x)) + x
      ≈⟨ +-congʳ (+-congˡ (mul-map-T k x)) ⟩
    (a * θ (Φ k x) + T (suc k) x) + x
      ≈⟨ +-assoc _ _ _ ⟩
    a * θ (Φ k x) + (T (suc k) x + x)
      ≈⟨ +-congˡ (+-comm _ _) ⟩
    a * θ (Φ k x) + (x + T (suc k) x)
      ≈⟨ sym (+-assoc _ _ _) ⟩
    (a * θ (Φ k x) + x) + T (suc k) x
      ≈⟨ +-congʳ (telescope k x) ⟩
    (Φ k x + T k x) + T (suc k) x ∎

  -- main lemma: norm 1 and θ^k = id give a * θ (Φ k x) = Φ k x
  mul-map-Φ : ∀ k → P k ≈ 1# → (∀ y → θ^ k y ≈ y) → ∀ x →
              a * θ (Φ k x) ≈ Φ k x
  mul-map-Φ k Pk θk x = +-cancelʳ x _ _ (begin
    a * θ (Φ k x) + x ≈⟨ telescope k x ⟩
    Φ k x + T k x     ≈⟨ +-congˡ (trans (*-cong Pk (θk x)) (*-identityˡ x)) ⟩
    Φ k x + x         ∎)
