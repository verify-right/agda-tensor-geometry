{-# OPTIONS --safe --without-K #-}
-- The Witt carry of 𝔽_p = ℤ/p for every prime p, as the reduction of the integer carry.
--
-- Let c be the integer carry of `Arithmetic.WittCarryPrime` (p·c(x,y) = x^p + y^p − (x+y)^p) and
-- modp : ℤ → 𝔽_p the reduction homomorphism (`Arithmetic.ModPHom`). Put
--     carryF a b = modp (c (toℕ a) (toℕ b)).
-- Since c respects congruence mod p in each argument (`Arithmetic.WittCarryPrimeMod`), modp ∘ c
-- factors through modp × modp (`carryF-lift`). Every axiom of `Arithmetic.WittLength2Carry.Carry`
-- is then the image under modp of an integer identity.
-- Reference: Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5.
module Arithmetic.WittLength2FpCarry where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
import Data.Nat.DivMod as DM
import Data.Nat.Divisibility as ND
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_; 0ℤ)
import Data.Integer.Properties as ZP
import Data.Integer.Divisibility.Signed as ZD
open ZD using (_∣_; divides)
import Data.Integer.Divisibility as ZU
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Modular.Base using (modulus)

module _ (k : ℕ) (prime : Prime (modulus k)) where
  open import Arithmetic.FinPrimeField k prime using (F; reduce; _⊕_; _⊗_; ⊖_; 𝟘; 𝟙; isCommutativeRing; reduce-p)
  open import Arithmetic.ModPHom k prime using (modp; modp-+; modp-neg; modp-*+; toℕ-reduce)
  import Arithmetic.WittCarryPrimeMod as WM

  private
    p : ℕ
    p = modulus k
    N : ℤ
    N = + p

  Fp : CommutativeRing 0ℓ 0ℓ
  Fp = record
    { Carrier = F ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_
    ; 0# = 𝟘 ; 1# = 𝟙 ; isCommutativeRing = isCommutativeRing }

  private
    module R = CommutativeRing Fp

  -- p ∣ z ⇒ z ↦ 0.
  ∣⇒modp : ∀ {z} → N ∣ z → modp z ≡ 𝟘
  ∣⇒modp {z} (divides q eq) =
    trans (cong modp (trans eq (ZP.*-comm q N)))
      (trans (modp-*+ p q) (trans (cong (_⊗ modp q) reduce-p) (R.zeroˡ (modp q))))

  -- z ↦ 0 ⇒ p ∣ z.
  modp⇒∣ : ∀ z → modp z ≡ 𝟘 → N ∣ z
  modp⇒∣ (+ m) e = ZD.∣ᵤ⇒∣ (ND.m%n≡0⇒n∣m m p (trans (sym (toℕ-reduce m)) (cong toℕ e)))
  modp⇒∣ -[1+ m ] e = ZD.∣ᵤ⇒∣ (ND.m%n≡0⇒n∣m (suc m) p (trans (sym (toℕ-reduce (suc m))) (cong toℕ e′)))
    where
    e′ : reduce (suc m) ≡ 𝟘
    e′ = trans (sym (R.+-identityʳ (reduce (suc m))))
           (trans (cong (reduce (suc m) ⊕_) (sym e))
             (R.-‿inverseʳ (reduce (suc m))))

  -- modp is constant on classes mod p.
  modp-cong : ∀ {x y} → N ∣ (x - y) → modp x ≡ modp y
  modp-cong {x} {y} d = trans (sym (R.+-identityʳ (modp x)))
    (trans (cong (modp x ⊕_) (sym (R.-‿inverseˡ (modp y))))
      (trans (sym (R.+-assoc (modp x) (⊖ modp y) (modp y)))
        (trans (cong (_⊕ modp y) (trans (sym (trans (modp-+ x (- y)) (cong (modp x ⊕_) (modp-neg y)))) (∣⇒modp d)))
          (R.+-identityˡ (modp y)))))

  modp-cong⁻¹ : ∀ {x y} → modp x ≡ modp y → N ∣ (x - y)
  modp-cong⁻¹ {x} {y} e = modp⇒∣ (x - y)
    (trans (modp-+ x (- y)) (trans (cong (_⊕ modp (- y)) e)
      (trans (cong (modp y ⊕_) (modp-neg y)) (R.-‿inverseʳ (modp y)))))

  ι : F → ℤ
  ι a = + toℕ a

  modp-ι : ∀ a → modp (ι a) ≡ a
  modp-ι a = FP.toℕ-injective (trans (toℕ-reduce (toℕ a)) (DM.m<n⇒m%n≡m (FP.toℕ<n a)))

  open import Arithmetic.WittCarry using (_^_)
  private
    W = WM.carry-congˡ (suc k) prime
    Wʳ = WM.carry-congʳ (suc k) prime
    c = WM.carry (suc k) prime

  carryF : F → F → F
  carryF a b = modp (c (ι a) (ι b))

  -- The 𝔽_p carry is the reduction of the integer carry on any lifts.
  carryF-lift : ∀ a b x y → a ≡ modp x → b ≡ modp y → carryF a b ≡ modp (c x y)
  carryF-lift .(modp x) .(modp y) x y refl refl =
    trans (modp-cong {c (ι (modp x)) (ι (modp y))} {c x (ι (modp y))}
            (W (ι (modp x)) x (ι (modp y)) (modp-cong⁻¹ {ι (modp x)} {x} (modp-ι (modp x)))))
          (modp-cong {c x (ι (modp y))} {c x y}
            (Wʳ x (ι (modp y)) y (modp-cong⁻¹ {ι (modp y)} {y} (modp-ι (modp y)))))
