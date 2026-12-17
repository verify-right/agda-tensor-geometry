{-# OPTIONS --safe --without-K #-}
-- Finite geometric series in a ring: if aⁿ = 0 then 1 + a is invertible, with inverse Gₙ = Σ_{k<n} (−a)ᵏ.
--   `left` : (1 + a) Gₙ = 1 − (−a)ⁿ,  `right` : Gₙ (1 + a) = 1 − (−a)ⁿ   (any n, any a);
--   `inverse` : aⁿ = 0 ⇒ (1 + a) Gₙ = 1 = Gₙ (1 + a).
-- Supplies the inverse of 1 + δh in `Algebra.Perturbation` from a nilpotence bound (δh)ⁿ = 0.
open import Algebra.Bundles using (Ring)
module Algebra.GeometricInverse {c ℓ} (R : Ring c ℓ) where

open Ring R
open import Algebra.Properties.Ring R using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive; -0#≈0#)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid

module _ (a : Carrier) where
  -- p n = (−a)ⁿ,  q n = aⁿ,  G n = Σ_{k<n} (−a)ᵏ.
  p q G : ℕ → Carrier
  p zero = 1#
  p (suc n) = (- a) * p n
  q zero = 1#
  q (suc n) = a * q n
  G zero = 0#
  G (suc n) = 1# + (- a) * G n

  private
    comm : (1# + a) * (- a) ≈ (- a) * (1# + a)
    comm = trans (distribʳ _ _ _) (trans (+-cong (*-identityˡ _) (sym (-‿distribʳ-* a a)))
             (sym (trans (distribˡ _ _ _) (+-cong (*-identityʳ _) (sym (-‿distribˡ-* a a))))))
    tidy : ∀ n → (1# + a) + (- a) * (1# - p n) ≈ 1# - p (suc n)
    tidy n = trans (+-congˡ (trans (distribˡ _ _ _) (+-cong (*-identityʳ _) (sym (-‿distribʳ-* (- a) (p n))))))
      (trans (sym (+-assoc _ _ _)) (+-congʳ (trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseʳ a)) (+-identityʳ 1#)))))

  left : ∀ n → (1# + a) * G n ≈ 1# - p n
  left zero = trans (zeroʳ _) (sym (-‿inverseʳ 1#))
  left (suc n) = begin
    (1# + a) * (1# + (- a) * G n)            ≈⟨ distribˡ _ _ _ ⟩
    (1# + a) * 1# + (1# + a) * ((- a) * G n)  ≈⟨ +-cong (*-identityʳ _) (trans (sym (*-assoc _ _ _)) (trans (*-congʳ comm) (*-assoc _ _ _))) ⟩
    (1# + a) + (- a) * ((1# + a) * G n)        ≈⟨ +-congˡ (*-congˡ (left n)) ⟩
    (1# + a) + (- a) * (1# - p n)              ≈⟨ tidy n ⟩
    1# - p (suc n)                             ∎

  right : ∀ n → G n * (1# + a) ≈ 1# - p n
  right zero = trans (zeroˡ _) (sym (-‿inverseʳ 1#))
  right (suc n) = begin
    (1# + (- a) * G n) * (1# + a)              ≈⟨ distribʳ _ _ _ ⟩
    1# * (1# + a) + ((- a) * G n) * (1# + a)   ≈⟨ +-cong (*-identityˡ _) (*-assoc _ _ _) ⟩
    (1# + a) + (- a) * (G n * (1# + a))        ≈⟨ +-congˡ (*-congˡ (right n)) ⟩
    (1# + a) + (- a) * (1# - p n)              ≈⟨ tidy n ⟩
    1# - p (suc n)                             ∎

  -- (−a)ⁿ = ± aⁿ.
  data Sign (n : ℕ) : Set ℓ where
    plus : p n ≈ q n → Sign n
    minus : p n ≈ - q n → Sign n

  sgn : ∀ n → Sign n
  sgn zero = plus refl
  sgn (suc n) with sgn n
  ... | plus e = minus (trans (*-congˡ e) (sym (-‿distribˡ-* a (q n))))
  ... | minus e = plus (trans (*-congˡ e) (trans (sym (-‿distribˡ-* a (- q n))) (trans (-‿cong (sym (-‿distribʳ-* a (q n)))) (-‿involutive _))))

  p-zero : ∀ n → q n ≈ 0# → p n ≈ 0#
  p-zero n z with sgn n
  ... | plus e = trans e z
  ... | minus e = trans e (trans (-‿cong z) -0#≈0#)

  inverse : ∀ n → q n ≈ 0# → ((1# + a) * G n ≈ 1#) × (G n * (1# + a) ≈ 1#)
  inverse n z = trans (left n) one , trans (right n) one
    where
    one : 1# - p n ≈ 1#
    one = trans (+-congˡ (trans (-‿cong (p-zero n z)) -0#≈0#)) (+-identityʳ 1#)
