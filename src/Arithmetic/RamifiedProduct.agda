{-# OPTIONS --safe --without-K #-}
-- Horner multiplication modulo Xᵇ − p. At each step the constant
-- coefficient has weight 0 modulo b, while all finite tail weights
-- after shifting lie in residues 1,…,b−1. Multiplication by the
-- same vector preserves this separation unless both terms vanish.
open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedProduct (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

open import Arithmetic.RamifiedWeight q prime k
open import Arithmetic.RamifiedSum q prime k
open import NumberTheory.IntegerValuation q using (ℕ∞; _⊓∞_; _+∞_; v∞; v∞-mul)
open import Data.Maybe.Base using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (∃; _×_; _,_)
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (_%_; m*n%n≡0; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Integer.Base as Z using (ℤ; 0ℤ)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  Position : ℕ → ℕ∞ → Set
  Position n w = ∀ j → w ≡ just j → ∃ λ i → i < n × (∃ λ v → j ≡ i + v * b)

  choose : ∀ n x y → Position n x → Position n y → Position n (x ⊓∞ y)
  choose n nothing y f g = g
  choose n (just x) nothing f g = f
  choose n (just x) (just y) f g with N.⊓-sel x y
  ... | inj₁ e = subst (Position n) (cong just (sym e)) f
  ... | inj₂ e = subst (Position n) (cong just (sym e)) g

  position : ∀ {n} (xs : Vec ℤ n) → Position n (weight xs)
  position [] j ()
  position {suc n} (x ∷ xs) = choose (suc n) (scale 0 (v∞ x)) (up (weight xs))
    (head (v∞ x)) (tail (weight xs) (position xs))
    where
    head : ∀ v → Position (suc n) (scale 0 v)
    head nothing j ()
    head (just v) j refl = 0 , s≤s z≤n , v , refl
    tail : ∀ w → Position n w → Position (suc n) (up w)
    tail nothing h j ()
    tail (just v) h j refl =
      let i , lt , e , eq = h v refl in suc i , s≤s lt , e , cong suc eq

  separate : ∀ {n} → n ≤ k → ∀ v w → Position n w → Apart (scale 0 v) (up w)
  separate le nothing w h j ()
  separate le (just v) nothing h j eq ()
  separate le (just v) (just w) h j eq eq′ =
    let i , lt , e , repr = h w refl
        same = trans (just-injective (trans eq (sym eq′))) (cong suc repr)
    in absurd (trans (sym (m*n%n≡0 v b)) (trans (cong (_% b) same)
      (trans ([m+kn]%n≡m%n (suc i) e b) (m<n⇒m%n≡m (s≤s (N.≤-trans lt le))))))
    where
    absurd : ∀ {i} → 0 ≡ suc i → ⊥
    absurd ()

  translate : ∀ x y z → Apart x y → Apart (x +∞ z) (y +∞ z)
  translate nothing y z h i ()
  translate (just x) nothing z h i eq ()
  translate (just x) (just y) nothing h i ()
  translate (just x) (just y) (just z) h i e f = h x refl
    (cong just (N.+-cancelʳ-≡ z y x (just-injective (trans f (sym e)))))

  move : ∀ x y → up (x +∞ y) ≡ up x +∞ y
  move nothing y = refl
  move (just x) nothing = refl
  move (just x) (just y) = refl

  distrib : ∀ x y z → (x ⊓∞ y) +∞ z ≡ (x +∞ z) ⊓∞ (y +∞ z)
  distrib nothing y z = refl
  distrib (just x) nothing nothing = refl
  distrib (just x) nothing (just z) = refl
  distrib (just x) (just y) nothing = refl
  distrib (just x) (just y) (just z) = cong just (N.+-distribʳ-⊓ z x y)

  scalar : ∀ x y → scale 0 (x +∞ y) ≡ scale 0 y +∞ scale 0 x
  scalar nothing nothing = refl
  scalar nothing (just y) = refl
  scalar (just x) nothing = refl
  scalar (just x) (just y) = cong just (trans (N.*-distribʳ-+ b x y) (N.+-comm (x * b) (y * b)))

  scalar-weight : ∀ {n} a (ys : Vec ℤ n) →
    weight (map (a Z.*_) ys) ≡ weight ys +∞ scale 0 (v∞ a)
  scalar-weight a [] = refl
  scalar-weight a (y ∷ ys) = trans (cong₂ _⊓∞_
    (trans (cong (scale 0) (v∞-mul prime a y)) (scalar (v∞ a) (v∞ y)))
    (trans (cong up (scalar-weight a ys)) (move (weight ys) (scale 0 (v∞ a)))))
    (sym (distrib (scale 0 (v∞ y)) (up (weight ys)) (scale 0 (v∞ a))))

  comm : ∀ x y → x +∞ y ≡ y +∞ x
  comm nothing nothing = refl
  comm nothing (just y) = refl
  comm (just x) nothing = refl
  comm (just x) (just y) = cong just (N.+-comm x y)

product : ∀ {n} → Vec ℤ n → Vec ℤ b → Vec ℤ b
product [] ys = replicate b 0ℤ
product (a ∷ xs) ys = map (a Z.*_) ys ⊞ step 0ℤ (product xs ys)

product-weight : ∀ {n} (xs : Vec ℤ n) ys → n ≤ b →
  weight (product xs ys) ≡ weight xs +∞ weight ys
product-weight [] ys le = zero-weight b
product-weight (a ∷ xs) ys (s≤s le) = trans (sum-weight X Y apart)
  (trans (cong₂ _⊓∞_ first rest) (sym (distrib x y z)))
  where
  X = map (a Z.*_) ys
  Y = step 0ℤ (product xs ys)
  x = scale 0 (v∞ a)
  y = up (weight xs)
  z = weight ys
  first : weight X ≡ x +∞ z
  first = trans (scalar-weight a ys) (comm z x)
  rest : weight Y ≡ y +∞ z
  rest = trans (weight-shift (product xs ys)) (trans
    (cong up (product-weight xs ys (N.m≤n⇒m≤1+n le))) (move (weight xs) z))
  apart : Apart (weight X) (weight Y)
  apart i e f = translate x y z (separate le (v∞ a) (weight xs) (position xs))
    i (trans (sym first) e) (trans (sym rest) f)
