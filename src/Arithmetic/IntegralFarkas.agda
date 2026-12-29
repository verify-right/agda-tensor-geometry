{-# OPTIONS --safe --without-K #-}
-- A rational cone derivation becomes a sum of input rows after
-- multiplication by one positive integer. No division in the output.
module Arithmetic.IntegralFarkas where

open import Arithmetic.FarkasComplete
open import Algebra.RationalAMGM using (ν; ν-+; ν-*; ν-mono; den-clear)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_; ↧ₙ_)
import Data.Rational.Properties as Q
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)

private variable n : ℕ

data Sum (S : List (Row n)) : Row n → Set where
  empty : Sum S (row 0ᵛ 0ℚ)
  use : ∀ {r} → r ∈ S → Sum S r
  join : ∀ {r s} → Sum S r → Sum S s → Sum S (r ⊕ s)

private
  assoc : ∀ x y (r : Row n) → x ⊙ (y ⊙ r) ≡ (x * y) ⊙ r
  assoc x y (row a b) = cong₂ row (go a) (sym (Q.*-assoc x y b))
    where
    go : ∀ {k} (v : Vec ℚ k) → scaleᵛ x (scaleᵛ y v) ≡ scaleᵛ (x * y) v
    go [] = refl
    go (z ∷ v) = cong₂ _∷_ (sym (Q.*-assoc x y z)) (go v)

  distribute : ∀ x (r s : Row n) → (x ⊙ r) ⊕ (x ⊙ s) ≡ x ⊙ (r ⊕ s)
  distribute x (row a b) (row c d) = cong₂ row (go a c) (sym (Q.*-distribˡ-+ x b d))
    where
    go : ∀ {k} (v w : Vec ℚ k) → (scaleᵛ x v +ᵛ scaleᵛ x w) ≡ scaleᵛ x (v +ᵛ w)
    go [] [] = refl
    go (u ∷ v) (z ∷ w) = cong₂ _∷_ (sym (Q.*-distribˡ-+ x u z)) (go v w)

  repeat : ∀ {S : List (Row n)} {r} k → Sum S r → Sum S (ν k ⊙ r)
  repeat {S = S} {row a b} N.zero h = subst (Sum S) (cong₂ row (go a) (sym (Q.*-zeroˡ b))) empty
    where
    go : ∀ {k} (v : Vec ℚ k) → 0ᵛ ≡ scaleᵛ 0ℚ v
    go [] = refl
    go (x ∷ v) = cong₂ _∷_ (sym (Q.*-zeroˡ x)) (go v)
  repeat {S = S} {row a b} (suc k) h =
    subst (Sum S) (cong₂ row (go a) (step b)) (join h (repeat k h))
    where
    step : ∀ x → x + ν k * x ≡ ν (suc k) * x
    step x = trans (cong (_+ ν k * x) (sym (Q.*-identityˡ x)))
      (trans (sym (Q.*-distribʳ-+ x 1ℚ (ν k))) (cong (_* x) (sym (ν-+ 1 k))))
    go : ∀ {m} (v : Vec ℚ m) → (v +ᵛ scaleᵛ (ν k) v) ≡ scaleᵛ (ν (suc k)) v
    go [] = refl
    go (x ∷ v) = cong₂ _∷_ (step x) (go v)

  scaled : ∀ {S : List (Row n)} {r} x y k → ν k * x ≡ y →
    Sum S (x ⊙ r) → Sum S (y ⊙ r)
  scaled {S = S} {r} x y k eq h = subst (Sum S)
    (trans (assoc (ν k) x r) (cong (_⊙ r) eq)) (repeat k h)

  clear-factor : ∀ q → 0ℚ ≤ q → ∃ λ d → ∃ λ a → q * ν (suc d) ≡ ν a
  clear-factor q h = Data.Rational.Base.ℚ.denominator-1 q , den-clear q h

clear : ∀ {S : List (Row n)} {r} → Der S r → ∃ λ d → Sum S (ν (suc d) ⊙ r)
clear (ax m) = 0 , repeat 1 (use m)
clear zero = 0 , repeat 1 empty
clear {S = S} (add {r} {s} h g) with clear h | clear g
... | i , a | j , b = j N.+ i N.* suc j , subst (Sum S) (distribute z r s)
  (join (scaled {r = r} x z (suc j) (trans (Q.*-comm y x) eq) a)
        (scaled {r = s} y z (suc i) eq b))
  where
  x = ν (suc i)
  y = ν (suc j)
  z = ν (suc i N.* suc j)
  eq = sym (ν-* (suc i) (suc j))
clear {S = S} (scl {q} {r} h g) with clear g | clear-factor q h
... | i , a | j , k , eq = j N.+ i N.* suc j ,
  subst (Sum S) (sym (assoc z q r)) (scaled {r = r} x (z * q) k law a)
  where
  x = ν (suc i)
  y = ν (suc j)
  z = ν (suc i N.* suc j)
  law : ν k * x ≡ z * q
  law = trans (Q.*-comm (ν k) x) (trans (cong (x *_) (trans (sym eq) (Q.*-comm q y)))
    (trans (sym (Q.*-assoc x y q)) (cong (_* q) (sym (ν-* (suc i) (suc j))))))

open import Data.List.Relation.Unary.All using (All)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (positive)

private
  scale-zero : ∀ q → scaleᵛ q (0ᵛ {n}) ≡ 0ᵛ
  scale-zero {N.zero} q = refl
  scale-zero {suc n} q = cong₂ _∷_ (Q.*-zeroʳ q) (scale-zero {n} q)

-- Infeasibility needs only addition, even when the input rows are rational.
alternative : (S : List (Row n)) →
  (∃ λ x → All (Sat x) S) ⊎ (∃ λ b → b < 0ℚ × Sum S (row 0ᵛ b))
alternative {n} S with farkas n S
... | inj₁ ok = inj₁ ok
... | inj₂ (b , lt , h) with clear h
...   | d , e = inj₂ (z * b , neg , subst (λ v → Sum S (row v (z * b))) (scale-zero z) e)
  where
  z = ν (suc d)
  pos : 0ℚ < z
  pos = Q.<-≤-trans (Q.positive⁻¹ 1ℚ) (ν-mono {1} {suc d} (N.s≤s N.z≤n))
  neg : z * b < 0ℚ
  neg = Q.<-≤-trans (Q.*-monoʳ-<-pos z {{positive pos}} lt) (Q.≤-reflexive (Q.*-zeroʳ z))
