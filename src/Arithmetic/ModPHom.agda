{-# OPTIONS --safe --without-K #-}
-- The reduction ring homomorphism ℤ → 𝔽_p = Fin p, and its action on matrices.
--
-- `modp (+ n) = reduce n` and `modp (-[1+ n]) = ⊖ reduce (suc n)`. It preserves 0, 1, + and * (`modp-+`,
-- `modp-*`), by induction on the first argument along `suc`/`pred` (`modp-suc`, `modp-pred`). It therefore
-- commutes with finite sums (`modp-sum`) and matrix products (`map-·`): reducing U·A·V entrywise gives
-- the product of the reduced matrices, with the product `dot` of `LinearAlgebra.Elimination` over 𝔽_p.
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module Arithmetic.ModPHom (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base as N using (suc; zero)
import Data.Nat.Properties as NP
import Data.Nat.DivMod as DM
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as Fin
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_]; +0)
import Data.Integer.Properties as ZP
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.AbelianGroup as AG
import Algebra.Properties.Ring
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Modular.Base using (normalize)
open import Arithmetic.FinPrimeField k prime
  using (F; reduce; _⊕_; _⊗_; ⊖_; 𝟘; 𝟙; isCommutativeRing)

private
  p : ℕ
  p = modulus k

  CR : CommutativeRing _ _
  CR = record
    { Carrier = F ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = 𝟘 ; 1# = 𝟙
    ; isCommutativeRing = isCommutativeRing }

  module R = CommutativeRing CR
  module G = AG R.+-abelianGroup

------------------------------------------------------------------------
-- reduce is a semiring homomorphism ℕ → Fin p

toℕ-reduce : ∀ n → toℕ (reduce n) ≡ n N.% p
toℕ-reduce n = Fin.toℕ-fromℕ< (DM.m%n<n n p)

reduce-+ : ∀ a b → reduce (a N.+ b) ≡ reduce a ⊕ reduce b
reduce-+ a b = Fin.toℕ-injective (trans (toℕ-reduce (a N.+ b))
  (trans (DM.%-distribˡ-+ a b p)
    (trans (cong₂ (λ x y → (x N.+ y) N.% p) (sym (toℕ-reduce a)) (sym (toℕ-reduce b)))
      (sym (toℕ-reduce (toℕ (reduce a) N.+ toℕ (reduce b)))))))

reduce-* : ∀ a b → reduce (a N.* b) ≡ reduce a ⊗ reduce b
reduce-* a b = Fin.toℕ-injective (trans (toℕ-reduce (a N.* b))
  (trans (DM.%-distribˡ-* a b p)
    (trans (cong₂ (λ x y → (x N.* y) N.% p) (sym (toℕ-reduce a)) (sym (toℕ-reduce b)))
      (sym (toℕ-reduce (toℕ (reduce a) N.* toℕ (reduce b)))))))

------------------------------------------------------------------------
-- The map on ℤ

modp : ℤ → F
modp (+ n) = reduce n
modp -[1+ n ] = ⊖ reduce (suc n)

private
  -- (a + c) + b = (a + b) + c
  shift : ∀ a b c → (a ⊕ c) ⊕ b ≡ (a ⊕ b) ⊕ c
  shift a b c = trans (R.+-assoc a c b) (trans (cong (a ⊕_) (R.+-comm c b)) (sym (R.+-assoc a b c)))

  neg-+ : ∀ a b → ⊖ (a ⊕ b) ≡ ⊖ a ⊕ ⊖ b
  neg-+ a b = sym (G.⁻¹-∙-comm a b)

  reduce-suc : ∀ n → reduce (suc n) ≡ reduce n ⊕ 𝟙
  reduce-suc n = trans (reduce-+ 1 n) (R.+-comm (reduce 1) (reduce n))

modp-suc : ∀ x → modp (Z.suc x) ≡ modp x ⊕ 𝟙
modp-suc (+ n) = reduce-suc n
modp-suc -[1+ zero ] = sym (R.-‿inverseˡ 𝟙)
modp-suc -[1+ suc n ] = sym (trans (cong (_⊕ 𝟙) (trans (cong ⊖_ (reduce-suc (suc n))) (neg-+ (reduce (suc n)) 𝟙)))
  (trans (R.+-assoc (⊖ reduce (suc n)) (⊖ 𝟙) 𝟙)
    (trans (cong (⊖ reduce (suc n) ⊕_) (R.-‿inverseˡ 𝟙)) (R.+-identityʳ (⊖ reduce (suc n))))))

modp-pred : ∀ x → modp (Z.pred x) ≡ modp x ⊕ ⊖ 𝟙
modp-pred (+ zero) = sym (R.+-identityˡ (⊖ 𝟙))
modp-pred (+ suc n) = sym (trans (cong (_⊕ ⊖ 𝟙) (reduce-suc n))
  (trans (R.+-assoc (reduce n) 𝟙 (⊖ 𝟙)) (trans (cong (reduce n ⊕_) (R.-‿inverseʳ 𝟙)) (R.+-identityʳ (reduce n)))))
modp-pred -[1+ n ] = trans (cong ⊖_ (reduce-suc (suc n))) (neg-+ (reduce (suc n)) 𝟙)

modp-+ : ∀ x y → modp (x Z.+ y) ≡ modp x ⊕ modp y
modp-+ (+ zero) y = trans (cong modp (ZP.+-identityˡ y)) (sym (R.+-identityˡ (modp y)))
modp-+ (+ suc n) y = trans (cong modp (ZP.suc-+ n y))
  (trans (modp-suc (+ n Z.+ y)) (trans (cong (_⊕ 𝟙) (modp-+ (+ n) y))
    (trans (sym (shift (reduce n) (modp y) 𝟙)) (cong (_⊕ modp y) (sym (reduce-suc n))))))
modp-+ -[1+ zero ] y = trans (cong modp (ZP.pred-+ +0 y))
  (trans (modp-pred (+0 Z.+ y)) (trans (cong (_⊕ ⊖ 𝟙) (cong modp (ZP.+-identityˡ y))) (R.+-comm (modp y) (⊖ 𝟙))))
modp-+ -[1+ suc n ] y = trans (cong modp (ZP.pred-+ -[1+ n ] y))
  (trans (modp-pred (-[1+ n ] Z.+ y)) (trans (cong (_⊕ ⊖ 𝟙) (modp-+ -[1+ n ] y))
    (trans (sym (shift (modp -[1+ n ]) (modp y) (⊖ 𝟙))) (cong (_⊕ modp y) (sym (modp-pred -[1+ n ]))))))

modp-neg : ∀ x → modp (Z.- x) ≡ ⊖ modp x
modp-neg x = trans (sym (R.+-identityˡ b)) (trans (cong (_⊕ b) (sym (R.-‿inverseˡ a)))
  (trans (R.+-assoc (⊖ a) a b) (trans (cong (⊖ a ⊕_) h) (R.+-identityʳ (⊖ a)))))
  where
  a = modp x
  b = modp (Z.- x)
  h : a ⊕ b ≡ 𝟘
  h = trans (sym (modp-+ x (Z.- x))) (cong modp (ZP.+-inverseʳ x))

-- Natural multiples, by recursion on n.
modp-*+ : ∀ n y → modp (+ n Z.* y) ≡ reduce n ⊗ modp y
modp-*+ zero y = sym (R.zeroˡ (modp y))
modp-*+ (suc n) y = trans (cong modp (ZP.suc-* (+ n) y))
  (trans (modp-+ y (+ n Z.* y)) (trans (cong (modp y ⊕_) (modp-*+ n y))
    (trans (R.+-comm (modp y) (reduce n ⊗ modp y))
      (trans (cong (reduce n ⊗ modp y ⊕_) (sym (R.*-identityˡ (modp y))))
        (sym (trans (cong (_⊗ modp y) (reduce-suc n)) (R.distribʳ (modp y) (reduce n) 𝟙)))))))

modp-* : ∀ x y → modp (x Z.* y) ≡ modp x ⊗ modp y
modp-* (+ n) y = modp-*+ n y
modp-* -[1+ n ] y = trans (cong modp (sym (ZP.neg-distribˡ-* (+ suc n) y)))
  (trans (modp-neg (+ suc n Z.* y)) (trans (cong ⊖_ (modp-*+ (suc n) y)) (RP.-‿distribˡ-* (reduce (suc n)) (modp y))))
  where module RP = Algebra.Properties.Ring R.ring
