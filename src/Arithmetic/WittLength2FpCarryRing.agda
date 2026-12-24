{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.WittLength2Carry.Carry` for 𝔽_p, every prime p, so that W₂(𝔽_p) is a commutative ring.
-- Here φ(a) = a^p, the constant p is 0 in 𝔽_p, and carry is `carryF` of `Arithmetic.WittLength2FpCarry`.
-- Each axiom is the image under modp : ℤ → 𝔽_p of the integer identity in `Arithmetic.WittCarryPrime`
-- (p·c(x,y) = x^p + y^p − (x+y)^p, symmetry, c(0,y) = 0, cocycle) or `Arithmetic.WittCarryPrimeMod`
-- (homogeneity). The divisibility p ∣ x^p + y^p − (x+y)^p behind the integer carry is
-- `Algebra.Frobenius.prime-divides` (Mathlib `Nat.Prime.dvd_choose_self`, Mathlib/Data/Nat/Choose/Dvd.lean).
-- Reference: Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5.
module Arithmetic.WittLength2FpCarryRing where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Integer.Base as Z using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Modular.Base using (modulus)
open import Arithmetic.WittCarry using (_^_)
import Arithmetic.WittCarryPrime as WCP
import Arithmetic.WittCarryPrimeMod as WM
import Arithmetic.WittLength2FpCarry as B
import Arithmetic.WittLength2Carry as WC
open import Algebra.Bundles using (CommutativeRing)

module _ (k : ℕ) (prime : Prime (modulus k)) where
  open import Arithmetic.FinPrimeField k prime using (F; _⊕_; _⊗_; 𝟘; 𝟙; isCommutativeRing)
  open import Arithmetic.ModPHom k prime using (modp; modp-+; modp-*+; modp-*)
  Fp = B.Fp k prime
  ι = B.ι k prime
  modp-ι = B.modp-ι k prime
  modp-cong : ∀ {x y} → (+ modulus k) ∣ (x - y) → modp x ≡ modp y
  modp-cong {x} {y} = B.modp-cong k prime {x} {y}
  carryF = B.carryF k prime
  carryF-lift = B.carryF-lift k prime
  private
    module R = CommutativeRing Fp
    module Cw = WC Fp
    P : ℕ
    P = modulus k
    c : ℤ → ℤ → ℤ
    c = WM.carry (suc k) prime

  fpow : F → ℕ → F
  fpow a zero = 𝟙
  fpow a (suc n) = a ⊗ fpow a n

  modp-pow : ∀ z n → modp (z ^ n) ≡ fpow (modp z) n
  modp-pow z zero = refl
  modp-pow z (suc n) = trans (modp-* z (z ^ n)) (cong (modp z ⊗_) (modp-pow z n))

  φ : F → F
  φ a = fpow a P

  φ-lift : ∀ a → φ a ≡ modp (ι a ^ P)
  φ-lift a = trans (cong (λ t → fpow t P) (sym (modp-ι a))) (sym (modp-pow (ι a) P))

  lift⊕ : ∀ a b → a ⊕ b ≡ modp (ι a + ι b)
  lift⊕ a b = trans (cong₂ _⊕_ (sym (modp-ι a)) (sym (modp-ι b))) (sym (modp-+ (ι a) (ι b)))

  lift⊗ : ∀ a b → a ⊗ b ≡ modp (ι a * ι b)
  lift⊗ a b = trans (cong₂ _⊗_ (sym (modp-ι a)) (sym (modp-ι b))) (sym (modp-* (ι a) (ι b)))

  φ-1 : ∀ n → fpow 𝟙 n ≡ 𝟙
  φ-1 zero = refl
  φ-1 (suc n) = trans (R.*-identityˡ (fpow 𝟙 n)) (φ-1 n)

  -- φ(a+b) = φ(a) + φ(b): the integer identity gives p ∣ x^p + y^p − (x+y)^p.
  φ-add : ∀ a b → φ (a ⊕ b) ≡ φ a ⊕ φ b
  φ-add a b = trans (cong φ (lift⊕ a b)) (trans (sym (modp-pow (ι a + ι b) P))
    (trans (sym (modp-cong {(ι a ^ P) + (ι b ^ P)} {(ι a + ι b) ^ P} d))
      (trans (modp-+ (ι a ^ P) (ι b ^ P)) (sym (cong₂ _⊕_ (φ-lift a) (φ-lift b))))))
    where
    d = divides (c (ι a) (ι b))
          (trans (sym (WM.carry-eq (suc k) prime (ι a) (ι b))) (ZP.*-comm (+ P) (c (ι a) (ι b))))

  c-zeroF : ∀ b → carryF 𝟘 b ≡ 𝟘
  c-zeroF b = trans (carryF-lift 𝟘 b 0ℤ (ι b) refl (sym (modp-ι b)))
    (cong modp (trans (WM.symmetric (suc k) prime 0ℤ (ι b)) (WCP.unit (suc k) prime (ι b))))

  c-cocycleF : ∀ a b d → carryF a b ⊕ carryF (a ⊕ b) d ≡ carryF b d ⊕ carryF a (b ⊕ d)
  c-cocycleF a b d =
    trans (cong (carryF a b ⊕_) (carryF-lift (a ⊕ b) d (ι a + ι b) (ι d) (lift⊕ a b) (sym (modp-ι d))))
    (trans (sym (modp-+ (c (ι a) (ι b)) (c (ι a + ι b) (ι d))))
    (trans (cong modp (WCP.cocycle (suc k) prime (ι a) (ι b) (ι d)))
    (trans (modp-+ (c (ι b) (ι d)) (c (ι a) (ι b + ι d)))
      (cong (carryF b d ⊕_) (sym (carryF-lift a (b ⊕ d) (ι a) (ι b + ι d) (sym (modp-ι a)) (lift⊕ b d)))))))

  c-homF : ∀ a b d → carryF (a ⊗ b) (a ⊗ d) ≡ φ a ⊗ carryF b d
  c-homF a b d =
    trans (carryF-lift (a ⊗ b) (a ⊗ d) (ι a * ι b) (ι a * ι d) (lift⊗ a b) (lift⊗ a d))
    (trans (cong modp (WM.carry-hom (suc k) prime (ι a) (ι b) (ι d)))
    (trans (modp-* (ι a ^ P) (c (ι b) (ι d)))
      (cong (_⊗ carryF b d) (sym (φ-lift a)))))

  carryFp : Cw.Carry
  carryFp = record
    { p = 𝟘
    ; φ = φ
    ; carry = carryF
    ; φ-cong = cong φ
    ; carry-cong = cong₂ carryF
    ; φ-0 = R.zeroˡ (fpow 𝟘 (suc k))
    ; φ-1 = φ-1 P
    ; φ-* = λ a b → trans (cong φ (lift⊗ a b))
        (trans (sym (modp-pow (ι a * ι b) P))
          (trans (cong modp (WM.^-* (suc k) prime (ι a) (ι b) P))
            (trans (modp-* (ι a ^ P) (ι b ^ P))
              (sym (cong₂ _⊗_ (φ-lift a) (φ-lift b))))))
    ; φ-+ = λ a b → trans (cong (φ (a ⊕ b) ⊕_) (R.zeroˡ (carryF a b)))
        (trans (R.+-identityʳ _) (φ-add a b))
    ; c-sym = λ a b → cong modp (WM.symmetric (suc k) prime (ι a) (ι b))
    ; c-zero = c-zeroF
    ; c-cocycle = c-cocycleF
    ; c-hom = c-homF
    }
