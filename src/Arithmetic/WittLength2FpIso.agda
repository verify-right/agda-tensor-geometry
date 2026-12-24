{-# OPTIONS --safe --without-K #-}
-- Φ : W₂(𝔽_p) → ℤ/p² is a ring homomorphism for every prime p: ⊕ and ⊗ part.
--
-- W₂(𝔽_p) is built from the carry of `Arithmetic.WittLength2FpCarryRing`. With ι : 𝔽_p → ℤ the
-- standard lift and N = p, the ghost component is Φ(a,b) = ι(a)^p + N·ι(b) ∈ ℤ.
-- Statements are congruences modulo N·N in ℤ.
-- Reference: Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5 (W₂(𝔽_p) ≅ ℤ/p²).
module Arithmetic.WittLength2FpIso where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Integer.Base as Z using (ℤ; +_; _+_; _-_; _*_)
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Modular.Base using (modulus)
open import Arithmetic.WittCarry using (_^_)
import Arithmetic.WittCarryPrimeMod as WM
import Arithmetic.WittLength2FpCarry as B
import Arithmetic.WittLength2FpCarryRing as CR
import Arithmetic.WittLength2FpGhost as G
import Arithmetic.WittLength2Carry as WC

module _ (k : ℕ) (prime : Prime (modulus k)) where
  open import Arithmetic.FinPrimeField k prime using (F; _⊕_; _⊗_; 𝟘; 𝟙)
  open import Arithmetic.ModPHom k prime using (modp; modp-+; modp-*)
  private
    Fp = CR.Fp k prime
    module W = WC Fp
    N : ℤ
    N = + modulus k
    cz : ℤ → ℤ → ℤ
    cz = WM.carry (suc k) prime
  ι = CR.ι k prime
  modp-ι = CR.modp-ι k prime
  φ = CR.φ k prime
  φ-lift = CR.φ-lift k prime
  lift⊕ = CR.lift⊕ k prime
  lift⊗ = CR.lift⊗ k prime
  carryF = CR.carryF k prime
  carryFp = CR.carryFp k prime

  _⊕′_ _⊗′_ : F × F → F × F → F × F
  _⊕′_ = W._⊕_ carryFp
  _⊗′_ = W._⊗_ carryFp

  Φz : F → F → ℤ
  Φz a b = ι a ^ modulus k + N * ι b

  infix 4 _≡[p²]_
  _≡[p²]_ : ℤ → ℤ → Set
  x ≡[p²] y = (N * N) ∣ (x - y)

  ⊕-hom : Set
  ⊕-hom = ∀ a b c d → Φz (proj₁ ((a , b) ⊕′ (c , d))) (proj₂ ((a , b) ⊕′ (c , d))) ≡[p²] (Φz a b + Φz c d)

  modp-cong⁻¹ : ∀ {x y} → modp x ≡ modp y → N ∣ (x - y)
  modp-cong⁻¹ {x} {y} = B.modp-cong⁻¹ k prime {x} {y}

  ⊕-h2 : ∀ a c → (N * N) ∣ ((ι (a ⊕ c) ^ modulus k) - ((ι a + ι c) ^ modulus k))
  ⊕-h2 a c = G.lift-p (suc k) (ι (a ⊕ c)) (ι a + ι c)
    (modp-cong⁻¹ {ι (a ⊕ c)} {ι a + ι c} (trans (modp-ι (a ⊕ c)) (lift⊕ a c)))

  ⊕-h3 : ∀ a b c d → N ∣ (ι ((b ⊕ d) ⊕ carryF a c) - ((ι b + ι d) + cz (ι a) (ι c)))
  ⊕-h3 a b c d = modp-cong⁻¹ {ι ((b ⊕ d) ⊕ carryF a c)} {(ι b + ι d) + cz (ι a) (ι c)}
    (trans (modp-ι ((b ⊕ d) ⊕ carryF a c))
      (sym (trans (modp-+ (ι b + ι d) (cz (ι a) (ι c)))
                  (cong (_⊕ carryF a c) (sym (lift⊕ b d))))))

  ⊕-hom-proof : ⊕-hom
  ⊕-hom-proof a b c d =
    G.comb⊕ N (ι (a ⊕ c) ^ modulus k) (ι a ^ modulus k) (ι c ^ modulus k) ((ι a + ι c) ^ modulus k)
      (cz (ι a) (ι c)) (ι ((b ⊕ d) ⊕ carryF a c)) (ι b) (ι d)
      (WM.carry-eq (suc k) prime (ι a) (ι c)) (⊕-h2 a c) (⊕-h3 a b c d)

  private module RR = CommutativeRing Fp

  ⊗-h2 : ∀ a c → (N * N) ∣ ((ι (a ⊗ c) ^ modulus k) - ((ι a ^ modulus k) * (ι c ^ modulus k)))
  ⊗-h2 a c = subst (λ w → (N * N) ∣ ((ι (a ⊗ c) ^ modulus k) - w))
    (WM.^-* (suc k) prime (ι a) (ι c) (modulus k))
    (G.lift-p (suc k) (ι (a ⊗ c)) (ι a * ι c)
      (modp-cong⁻¹ {ι (a ⊗ c)} {ι a * ι c} (trans (modp-ι (a ⊗ c)) (lift⊗ a c))))

  -- The correction term p·b·d vanishes in 𝔽_p.
  ⊗-second : ∀ a b c d → proj₂ ((a , b) ⊗′ (c , d)) ≡ (φ a ⊗ d) ⊕ (φ c ⊗ b)
  ⊗-second a b c d = trans
    (cong (((φ a ⊗ d) ⊕ (φ c ⊗ b)) ⊕_) (trans (cong (_⊗ d) (RR.zeroˡ b)) (RR.zeroˡ d)))
    (RR.+-identityʳ _)

  ⊗-h3 : ∀ a b c d →
    N ∣ (ι (proj₂ ((a , b) ⊗′ (c , d))) - ((ι a ^ modulus k) * ι d + (ι c ^ modulus k) * ι b))
  ⊗-h3 a b c d = modp-cong⁻¹ {ι (proj₂ ((a , b) ⊗′ (c , d)))} {(ι a ^ modulus k) * ι d + (ι c ^ modulus k) * ι b}
    (trans (modp-ι (proj₂ ((a , b) ⊗′ (c , d))))
    (trans (⊗-second a b c d)
      (sym (trans (modp-+ ((ι a ^ modulus k) * ι d) ((ι c ^ modulus k) * ι b))
        (cong₂ _⊕_
          (trans (modp-* (ι a ^ modulus k) (ι d))
                 (cong₂ _⊗_ (sym (φ-lift a)) (modp-ι d)))
          (trans (modp-* (ι c ^ modulus k) (ι b))
                 (cong₂ _⊗_ (sym (φ-lift c)) (modp-ι b))))))))

  ⊗-hom : Set
  ⊗-hom = ∀ a b c d → Φz (proj₁ ((a , b) ⊗′ (c , d))) (proj₂ ((a , b) ⊗′ (c , d))) ≡[p²] (Φz a b * Φz c d)

  ⊗-hom-proof : ⊗-hom
  ⊗-hom-proof a b c d =
    G.comb⊗ N (ι (a ⊗ c) ^ modulus k) (ι a ^ modulus k) (ι c ^ modulus k)
      (ι (proj₂ ((a , b) ⊗′ (c , d)))) (ι b) (ι d) (⊗-h2 a c) (⊗-h3 a b c d)
