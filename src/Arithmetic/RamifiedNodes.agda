{-# OPTIONS --safe --without-K #-}
-- OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry,
-- first differing digit argument preceding eq:L-nodes.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9612-L9628
-- Evaluate the same signed digit differences in bases p and π.
-- In both, a zero digit shifts the value by one, and a nonzero digit
-- forces value zero. No multiplicativity for general vectors is needed.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedNodes (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as D
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _+_; _-_; _*_; ∣_∣; ≢-nonZero)
import Data.Integer.Properties as Z
import Data.Integer.Divisibility.Signed as S
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base as V using (Vec; initLast)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import NumberTheory.Valuation q using (p; factorize; factorization; exponent-unique)
open import NumberTheory.IntegerValuation q using (v∞; v∞-nonzero; v∞-zero; _⊓∞_)
open import Arithmetic.RamifiedWeight q prime k

private
  unit : ∀ a → ¬ (+ p S.∣ a) → v∞ a ≡ just 0
  unit a h = trans (v∞-nonzero a {{nz}}) (cong just (exponent-unique
    (factorize ∣ a ∣ {{nz}}) (factorization 0 ∣ a ∣ (sym (NP.*-identityˡ ∣ a ∣)) (λ d → h (S.∣ᵤ⇒∣ d)))))
    where
    nz : N.NonZero ∣ a ∣
    nz = ≢-nonZero {a} λ eq → h (subst (+ p S.∣_) (sym eq) (S.∣ᵤ⇒∣ (D._∣0 p)))

  small : ∀ (i j : Fin p) → ∣ (+ toℕ i) - (+ toℕ j) ∣ N.< p
  small i j with NP.≤-total (toℕ i) (toℕ j)
  ... | inj₁ le = subst (N._< p) (sym (trans (cong ∣_∣ (Z.m-n≡m⊖n (toℕ i) (toℕ j))) (Z.∣⊖∣-≤ le)))
    (NP.≤-<-trans (NP.m∸n≤m (toℕ j) (toℕ i)) (toℕ<n j))
  ... | inj₂ le = subst (N._< p) (sym (trans (Z.∣i-j∣≡∣j-i∣ (+ toℕ i) (+ toℕ j))
    (trans (cong ∣_∣ (Z.m-n≡m⊖n (toℕ j) (toℕ i))) (Z.∣⊖∣-≤ le))))
    (NP.≤-<-trans (NP.m∸n≤m (toℕ i) (toℕ j)) (toℕ<n i))

  residue : ∀ a → ∣ a ∣ N.< p → a ≢ 0ℤ → ∀ z → v∞ (a + (+ p * z)) ≡ just 0
  residue a lt ne z = unit _ λ h → NP.≤⇒≯
    (D.∣⇒≤ {{≢-nonZero ne}} (S.∣⇒∣ᵤ {+ p} {a} (S.∣m+n∣n⇒∣m {+ p} {a} {+ p * z} h (S.∣m⇒∣m*n z S.∣-refl)))) lt

  leading : ∀ a → ∣ a ∣ N.< p → a ≢ 0ℤ → ∀ xs → weight (step a xs) ≡ just 0
  leading a lt ne xs with initLast xs
  ... | ys , z , eq = trans (cong (λ v → scale 0 v ⊓∞ up (weight ys)) (residue a lt ne z))
    (first (weight ys))
    where
    first : ∀ v → (just 0 ⊓∞ up v) ≡ just 0
    first nothing = refl
    first (just n) = refl

  zeros : ∀ n → Vec ℤ n
  zeros N.zero = V.[]
  zeros (suc n) = 0ℤ V.∷ zeros n

  zero-weight : ∀ n → weight (zeros n) ≡ nothing
  zero-weight N.zero = refl
  zero-weight (suc n) = cong up (zero-weight n)

-- Pairs of base-p digits, least significant first. Pad either side with zeros.
Digits : Set
Digits = List (Fin p × Fin p)

difference : Digits → ℤ
difference [] = 0ℤ
difference ((i , j) ∷ ds) = ((+ toℕ i) - (+ toℕ j)) + (+ p * difference ds)

lift : Digits → Vec ℤ b
lift [] = zeros b
lift ((i , j) ∷ ds) = step ((+ toℕ i) - (+ toℕ j)) (lift ds)

lift-weight : ∀ ds → weight (lift ds) ≡ v∞ (difference ds)
lift-weight [] = trans (zero-weight b) (sym v∞-zero)
lift-weight ((i , j) ∷ ds) = digit ((+ toℕ i) - (+ toℕ j)) (small i j)
  where
  digit : ∀ a → ∣ a ∣ N.< p → weight (step a (lift ds)) ≡ v∞ (a + (+ p * difference ds))
  digit a lt with a Z.≟ 0ℤ
  ... | yes refl = trans (weight-shift (lift ds)) (trans (cong up (lift-weight ds))
    (sym (trans (cong v∞ (Z.+-identityˡ _)) (times-p (difference ds)))))
  ... | no ne = trans (leading a lt ne (lift ds)) (sym (residue a lt ne (difference ds)))

node-difference : Digits → Vec ℤ b
node-difference ds = step 0ℤ (lift ds)

node-weight : ∀ ds → weight (node-difference ds) ≡ up (v∞ (difference ds))
node-weight ds = trans (weight-shift (lift ds)) (cong up (lift-weight ds))
