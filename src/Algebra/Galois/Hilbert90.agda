{-# OPTIONS --safe --without-K #-}

-- Hilbert 90, multiplicative form, conditional on a resolvent unit.
--
-- Let θ be a ring endomorphism of a commutative ring R with θ^k = id and
-- let a have norm P k ≈ 1.  If some x has Φ k x invertible, then y = Φ k x
-- is a unit with a * θ y ≈ y; hence θ y is a unit too and a ≈ y * (θ y)⁻¹.
--
-- Existence of such an x follows from Dedekind–Artin independence of the
-- characters θ^0, …, θ^(k-1) when R is a field; that step is not proved here.
--
-- Source: S. Lang, Algebra, GTM 211, Ch. VI, Thm. 10.1.
-- Builds on Algebra.Galois.Resolvent.mul-map-Φ.

open import Algebra using (CommutativeRing)
open import Level using (_⊔_)
open import Data.Product using (Σ; _×_; _,_)

module Algebra.Galois.Hilbert90 {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Algebra.Galois.Resolvent R as Res
open import Relation.Binary.Reasoning.Setoid setoid

-- y is a unit with inverse w
IsUnit : Carrier → Set (c ⊔ ℓ)
IsUnit y = Σ Carrier (λ w → y * w ≈ 1#)

module _ (θ : Carrier → Carrier)
         (θ-cong : ∀ {x y} → x ≈ y → θ x ≈ θ y)
         (θ-0 : θ 0# ≈ 0#)
         (θ-1 : θ 1# ≈ 1#)
         (θ-+ : ∀ x y → θ (x + y) ≈ θ x + θ y)
         (θ-* : ∀ x y → θ (x * y) ≈ θ x * θ y)
         (a : Carrier) where

  θ^ = Res.θ^ θ θ-cong θ-0 θ-1 θ-+ θ-* a
  P = Res.P θ θ-cong θ-0 θ-1 θ-+ θ-* a
  Φ = Res.Φ θ θ-cong θ-0 θ-1 θ-+ θ-* a
  mul-map-Φ = Res.mul-map-Φ θ θ-cong θ-0 θ-1 θ-+ θ-* a

  θ-unit : ∀ {y} → IsUnit y → IsUnit (θ y)
  θ-unit {y} (w , yw) = θ w , trans (sym (θ-* y w)) (trans (θ-cong yw) θ-1)

  -- a * θ y ≈ y for a unit y, and a = y * (θ y)⁻¹
  hilbert90-conditional :
    ∀ k → P k ≈ 1# → (∀ y → θ^ k y ≈ y) →
    (Σ Carrier (λ x → IsUnit (Φ k x))) →
    Σ Carrier (λ y → IsUnit y × IsUnit (θ y) × (a * θ y ≈ y))
  hilbert90-conditional k Pk θk (x , u) =
    Φ k x , u , θ-unit u , mul-map-Φ k Pk θk x

  -- quotient form: a ≈ y * w' where w' inverts θ y
  quotient-form : ∀ {y w'} → a * θ y ≈ y → θ y * w' ≈ 1# → a ≈ y * w'
  quotient-form {y} {w'} ay yw = begin
    a            ≈⟨ sym (*-identityʳ a) ⟩
    a * 1#       ≈⟨ *-congˡ (sym yw) ⟩
    a * (θ y * w') ≈⟨ sym (*-assoc _ _ _) ⟩
    (a * θ y) * w' ≈⟨ *-congʳ ay ⟩
    y * w'       ∎
