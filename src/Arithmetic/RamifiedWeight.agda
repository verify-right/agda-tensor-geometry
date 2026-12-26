{-# OPTIONS --safe --without-K #-}
-- Coefficient weight for πᵇ = p, in units where π has weight one.
-- The minimum of b vₚ(xᵢ) + i is infinite on the zero vector.
-- Multiplication by π rotates the coefficients and multiplies the
-- last by p. This increases the weight by one even at infinity.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedWeight (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

import Data.Nat.Properties as N
import Data.Nat.Divisibility as D
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_]; 0ℤ)
import Data.Integer.Properties as P
open import Data.Maybe.Base using (just; nothing)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; initLast; replicate)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import NumberTheory.Valuation q using (p; factorize; factorization; exponent-unique)
open import NumberTheory.IntegerValuation q using (ℕ∞; _⊓∞_; _+∞_; v∞; v∞-mul; v∞-nonzero; ⊓∞-zeroʳ)

b : ℕ
b = suc k

up : ℕ∞ → ℕ∞
up x = just 1 +∞ x

scale : ℕ → ℕ∞ → ℕ∞
scale i nothing = nothing
scale i (just v) = just (i + v * b)

weight : ∀ {n} → Vec ℤ n → ℕ∞
weight [] = nothing
weight (x ∷ xs) = scale 0 (v∞ x) ⊓∞ up (weight xs)

private
  assoc : ∀ x y z → (x ⊓∞ y) ⊓∞ z ≡ x ⊓∞ (y ⊓∞ z)
  assoc nothing y z = refl
  assoc (just x) nothing z = refl
  assoc (just x) (just y) nothing = refl
  assoc (just x) (just y) (just z) = cong just (N.⊓-assoc x y z)

  comm : ∀ x y → x ⊓∞ y ≡ y ⊓∞ x
  comm nothing nothing = refl
  comm nothing (just y) = refl
  comm (just x) nothing = refl
  comm (just x) (just y) = cong just (N.⊓-comm x y)

  distribute : ∀ x y → up (x ⊓∞ y) ≡ up x ⊓∞ up y
  distribute nothing y = refl
  distribute (just x) nothing = refl
  distribute (just x) (just y) = refl

  shift : ∀ i x → up (scale i x) ≡ scale (suc i) x
  shift i nothing = refl
  shift i (just x) = refl

  append : ∀ {n} (xs : Vec ℤ n) z →
    weight (xs ∷ʳ z) ≡ weight xs ⊓∞ scale n (v∞ z)
  append [] z = ⊓∞-zeroʳ (scale 0 (v∞ z))
  append {suc n} (x ∷ xs) z = trans (cong (scale 0 (v∞ x) ⊓∞_) (trans (cong up (append xs z))
    (trans (distribute (weight xs) (scale n (v∞ z))) (cong (up (weight xs) ⊓∞_) (shift n (v∞ z))))))
    (sym (assoc (scale 0 (v∞ x)) (up (weight xs)) (scale (suc n) (v∞ z))))

  vp : v∞ (+ p) ≡ just 1
  vp = trans (v∞-nonzero (+ p)) (cong just (exponent-unique (factorize p)
    (factorization 1 1 (sym (trans (N.*-identityʳ (p * 1)) (N.*-identityʳ p)))
      λ d → impossible (D.∣1⇒≡1 d))))
    where
    open import Data.Empty using (⊥)
    impossible : p ≡ 1 → ⊥
    impossible ()

times-p : ∀ z → v∞ (+ p Z.* z) ≡ up (v∞ z)
times-p z = trans (v∞-mul prime (+ p) z) (cong (_+∞ v∞ z) vp)

-- Horner step a + πx on canonical representatives of degree < b.
step : ℤ → Vec ℤ b → Vec ℤ b
step a xs = let ys , z , _ = initLast xs in (a Z.+ (+ p Z.* z)) ∷ ys

weight-shift : ∀ xs → weight (step 0ℤ xs) ≡ up (weight xs)
weight-shift xs with initLast xs
... | ys , z , eq = trans (cong (_⊓∞ up (weight ys))
    (trans (cong (λ w → scale 0 (v∞ w)) (P.+-identityˡ (+ p Z.* z)))
      (trans (cong (scale 0) (times-p z)) (wrap (v∞ z)))))
  (trans (comm (up (scale k (v∞ z))) (up (weight ys)))
    (trans (sym (distribute (weight ys) (scale k (v∞ z))))
      (cong up (sym (trans (cong weight eq) (append ys z))))))
  where
  wrap : ∀ v → scale 0 (up v) ≡ up (scale k v)
  wrap nothing = refl
  wrap (just v) = refl

zero-weight : ∀ n → weight (replicate n 0ℤ) ≡ nothing
zero-weight zero = refl
zero-weight (suc n) = cong up (zero-weight n)

weight-zero : ∀ {n} (xs : Vec ℤ n) → weight xs ≡ nothing → xs ≡ replicate n 0ℤ
weight-zero [] h = refl
weight-zero ((+ zero) ∷ xs) h = cong (0ℤ ∷_) (weight-zero xs (invert (weight xs) h))
  where
  invert : ∀ v → up v ≡ nothing → v ≡ nothing
  invert nothing _ = refl
  invert (just _) ()
weight-zero ((+ suc n) ∷ xs) h with weight xs | h
... | nothing | ()
... | just v | ()
weight-zero (-[1+ n ] ∷ xs) h with weight xs | h
... | nothing | ()
... | just v | ()
