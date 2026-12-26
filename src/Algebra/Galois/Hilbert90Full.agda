{-# OPTIONS --safe --without-K #-}

-- Hilbert 90, multiplicative form, for a field with decidable equality.
--
-- Let K be a field, θ a ring endomorphism with θ^k = id (k ≥ 1) such that
-- θ^0, …, θ^(k-1) are pairwise apart (for i < j < k some x has
-- θ^i x ≉ θ^j x; i.e. θ has order exactly k), and let a have norm P k ≈ 1.
-- Then some unit y satisfies a * θ y ≈ y, so a = y / θ y.
--
-- The resolvent Φ k x = Σ_{i<k} P i * θ^i x has leading coefficient P 0 = 1 ≉ 0,
-- so by Artin independence (Algebra.Galois.CharacterIndependence) it is
-- nonzero for some x, hence a unit.  Algebra.Galois.Hilbert90 finishes.
--
-- Source: S. Lang, Algebra, GTM 211, Ch. VI, Thm. 10.1.

open import Algebra using (CommutativeRing)
open import Data.Nat using (ℕ; zero; suc; z<s)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Algebra.Galois.Hilbert90Full {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Algebra.Galois.Resolvent R as Res
import Algebra.Galois.CharacterIndependence R as Art
open import Algebra.Galois.Hilbert90 R using (IsUnit; θ-unit; hilbert90-conditional)
open import Relation.Binary.Reasoning.Setoid setoid

module _ (_≟_ : Decidable _≈_)
         (inv : ∀ {x} → x ≉ 0# → IsUnit x)
         (1≉0 : 1# ≉ 0#)
         (θ : Carrier → Carrier)
         (θ-cong : ∀ {x y} → x ≈ y → θ x ≈ θ y)
         (θ-0 : θ 0# ≈ 0#)
         (θ-1 : θ 1# ≈ 1#)
         (θ-+ : ∀ x y → θ (x + y) ≈ θ x + θ y)
         (θ-* : ∀ x y → θ (x * y) ≈ θ x * θ y)
         (a : Carrier) where

  θ^ = Res.θ^ θ θ-cong θ-0 θ-1 θ-+ θ-* a
  P  = Res.P θ θ-cong θ-0 θ-1 θ-+ θ-* a
  Φ  = Res.Φ θ θ-cong θ-0 θ-1 θ-+ θ-* a

  θ^-* : ∀ i x y → θ^ i (x * y) ≈ θ^ i x * θ^ i y
  θ^-* zero x y = refl
  θ^-* (suc i) x y = trans (θ-cong (θ^-* i x y)) (θ-* _ _)

  θ^-1 : ∀ i → θ^ i 1# ≈ 1#
  θ^-1 zero = refl
  θ^-1 (suc i) = trans (θ-cong (θ^-1 i)) θ-1

  S≈Φ : ∀ n y → Art.S P θ^ n y ≈ Φ n y
  S≈Φ zero y = refl
  S≈Φ (suc n) y = +-congʳ (S≈Φ n y)

  -- some x makes the resolvent invertible
  exists-unit-Φ :
    ∀ k → (∀ i j → i Data.Nat.< j → j Data.Nat.< suc k →
           Σ Carrier (λ x → θ^ i x ≉ θ^ j x)) →
    Σ Carrier (λ x → IsUnit (Φ (suc k) x))
  exists-unit-Φ k apart with Art.independence _≟_ inv θ^ θ^-* θ^-1 (suc k) P apart (0 , z<s , 1≉0)
  ... | y , Sy = y , inv (λ z → Sy (trans (S≈Φ (suc k) y) z))

  hilbert90 :
    ∀ k → P (suc k) ≈ 1# → (∀ y → θ^ (suc k) y ≈ y) →
    (∀ i j → i Data.Nat.< j → j Data.Nat.< suc k →
       Σ Carrier (λ x → θ^ i x ≉ θ^ j x)) →
    Σ Carrier (λ y → IsUnit y × (a * θ y ≈ y))
  hilbert90 k Pk θk apart with exists-unit-Φ k apart
  ... | x , u with hilbert90-conditional θ θ-cong θ-0 θ-1 θ-+ θ-* a (suc k) Pk θk (x , u)
  ...   | y , uy , _ , ay = y , uy , ay
