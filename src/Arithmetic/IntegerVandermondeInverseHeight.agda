{-# OPTIONS --safe --without-K #-}
-- Entrywise height witnesses need no normalization of rational fractions.
module Arithmetic.IntegerVandermondeInverseHeight where

open import Arithmetic.IntegerVandermondeEntry using (Grid; pivot; others; entry)
open import Arithmetic.IntegerLagrangeBounds
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.PreflatRational using (ℚ-1≉0)
open import Data.Integer.Base using (ℤ; ∣_∣; 0ℤ)
import Data.Integer.Properties as Z
import Data.Rational.Base as Q
import Data.Rational.Properties as R
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; suc; _+_; _^_; _≤_)
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Polynomial.UnitNodeVanishing R.+-*-commutativeRing using (Sep; sep-cons; Unit)
open import Polynomial.UnitNodeInterpolation Z.+-*-commutativeRing using (Bprod)
open import Polynomial.ListRing Z.+-*-commutativeRing using (coeff; eval)
open import Arithmetic.VandermondeInverse R.+-*-commutativeRing using (N)

private
  split : (P : ℤ → Set) → ∀ xs j → All P xs → P (pivot xs j) × All P (others xs j)
  split P (x ∷ xs) zero (h ∷ hs) = h , hs
  split P (x ∷ xs) (suc j) (h ∷ hs) =
    let a , bs = split P xs j hs in a , h ∷ bs

  unequal : ∀ a xs → All (λ b → Unit (b Q.+ (Q.- ι a))) (map ι xs) → All (a ≢_) xs
  unequal a [] [] = []
  unequal a (x ∷ xs) ((v , e) ∷ hs) = ne ∷ unequal a xs hs
    where
    ne : a ≢ x
    ne eq = ℚ-1≉0 (trans (sym e) (trans (cong (λ b → b Q.* v)
      (trans (cong (λ z → ι z Q.+ (Q.- ι a)) (sym eq)) (R.+-inverseʳ (ι a)))) (R.*-zeroˡ v)))

  distinct : ∀ xs j → Sep (map ι xs) → All (pivot xs j ≢_) (others xs j)
  distinct (x ∷ xs) zero (sep-cons h _) = unequal x xs h
  distinct (x ∷ xs) (suc j) (sep-cons h sep) =
    let ne , _ = split (x ≢_) xs j (unequal x xs h)
    in (λ e → ne (sym e)) ∷ distinct xs j sep

height : ∀ m xs (sep : Sep (map ι xs)) → All (λ b → ∣ b ∣ ≤ m) xs →
  ∀ (j k : Grid xs) → let n = length (others xs j) in
  ∃ λ u → ∃ λ v → v ≢ 0ℤ × ∣ u ∣ ≤ suc m ^ n × ∣ v ∣ ≤ (m + m) ^ n ×
    ι u ≡ ι v Q.* N (map ι xs) sep k j
height m xs sep h j k =
  let a = pivot xs j
      bs = others xs j
      ha , hs = split (λ b → ∣ b ∣ ≤ m) xs j h
  in coeff (Bprod bs) (toℕ k) , eval (Bprod bs) a ,
    denominator-nonzero a bs (distinct xs j sep) , numerator-bound m bs hs (toℕ k) ,
    denominator-bound m a bs ha hs , entry xs sep j k
