{-# OPTIONS --safe --without-K #-}
-- The Horner product on Vec ℤ b is multiplication in ℤ[X]/(Xᵇ − p), with propositional equality.
--   * `isomorphism`: the coefficient list is a ring isomorphism from (Vec ℤ b, _⊞_, product) onto ℤ[X]/(Xᵇ − p);
--   * `isCommutativeRing`, `commutativeRing`: the ring laws of `product`;
--   * `π-shift`: multiplication by π, the class of X, is `step 0ℤ`.
-- These are `Algebra.BinomialQuotient` at R = ℤ, c = p. The primality of p, a parameter of
-- `Arithmetic.RamifiedWeight`, is used by the valuation only.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedRing (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

open import Algebra.Bundles using (CommutativeRing; RawRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Morphism.Structures using (IsRingIsomorphism)
import Algebra.Morphism.RingMonomorphism as Monomorphism
open import Data.Integer.Base as Z using (ℤ; +_; -_; 0ℤ; 1ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate; toList)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise-≡⇒≡; ≡⇒Pointwise-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import NumberTheory.Valuation q using (p)
open import Arithmetic.RamifiedWeight q prime k using (b; step)
open import Arithmetic.RamifiedSum q prime k using (_⊞_)
open import Arithmetic.RamifiedProduct q prime k using (product)
import Algebra.BinomialQuotient +-*-commutativeRing (+ p) k as Quotient
open import Polynomial.ListRing +-*-commutativeRing using (Poly; polyRing; X; const; _*ₚ_; *-congˡ; X-shift; cons-cong)
open import Polynomial.ModIdeal polyRing Quotient.binomial using (Mod; _≈ᵖ_; lift; trans′; sym′)

private module Q = IsRingIsomorphism Quotient.isomorphism

-- Both products are the same recursion.
product-agrees : ∀ {n} (u : Vec ℤ n) v → product u v ≡ Quotient.product u v
product-agrees [] v = refl
product-agrees (a ∷ u) v = cong (λ w → map (a Z.*_) v ⊞ step 0ℤ w) (product-agrees u v)

zeros one π : Vec ℤ b
zeros = replicate b 0ℤ
one = Quotient.one
π = step 0ℤ one

rawRing : RawRing _ _
rawRing = record { Carrier = Vec ℤ b ; _≈_ = _≡_ ; _+_ = _⊞_ ; _*_ = product ; -_ = map -_ ; 0# = zeros ; 1# = one }

product-congruent : ∀ {n} (u : Vec ℤ n) v → toList (product u v) ≈ᵖ toList u *ₚ toList v
product-congruent u v = subst (λ w → toList w ≈ᵖ toList u *ₚ toList v) (sym (product-agrees u v)) (Quotient.product-congruent u v)

isomorphism : IsRingIsomorphism rawRing (CommutativeRing.rawRing Mod) toList
isomorphism = record
  { isRingMonomorphism = record
    { isRingHomomorphism = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record
              { isRelHomomorphism = record { cong = λ e → Q.⟦⟧-cong (≡⇒Pointwise-≡ e) }
              ; homo = Q.+-homo }
            ; ε-homo = Q.0#-homo }
          ; *-homo = product-congruent }
        ; 1#-homo = Q.1#-homo }
      ; -‿homo = Q.-‿homo }
    ; injective = λ e → Pointwise-≡⇒≡ (Q.injective e) }
  ; surjective = λ f → proj₁ (Q.surjective f) , λ e → proj₂ (Q.surjective f) (≡⇒Pointwise-≡ e) }

isCommutativeRing : IsCommutativeRing _≡_ _⊞_ product (map -_) zeros one
isCommutativeRing = Monomorphism.isCommutativeRing (IsRingIsomorphism.isRingMonomorphism isomorphism)
  (CommutativeRing.isCommutativeRing Mod)

commutativeRing : CommutativeRing _ _
commutativeRing = record { isCommutativeRing = isCommutativeRing }

private
  module M = CommutativeRing Mod

  shift-congruent : ∀ v → toList (step 0ℤ v) ≈ᵖ X *ₚ toList v
  shift-congruent v = trans′ (Quotient.step-congruent 0ℤ v) (sym′ (lift (X-shift (toList v))))

π-shift : ∀ v → product π v ≡ step 0ℤ v
π-shift v = Pointwise-≡⇒≡ (Q.injective (trans′ (product-congruent π v)
  (trans′ (M.*-cong (trans′ (shift-congruent one) (trans′ (M.*-cong (M.refl {X}) Q.1#-homo) (M.*-identityʳ X))) (M.refl {toList v}))
    (sym′ (shift-congruent v)))))
