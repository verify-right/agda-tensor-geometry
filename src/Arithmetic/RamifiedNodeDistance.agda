{-# OPTIONS --safe --without-K #-}
-- OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry,
-- node differences preceding eq:L-nodes.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9612-L9628
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedNodeDistance (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Data.Vec.Base as V using (Vec; init; last; zipWith)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import NumberTheory.Valuation q using (p)
open import NumberTheory.IntegerValuation q using (v∞)
open import Arithmetic.RamifiedWeight q prime k
open import Arithmetic.RamifiedNodes q prime k

private
  split : ∀ a c x y → (a + (+ p * x)) - (c + (+ p * y)) ≡ (a - c) + (+ p * (x - y))
  split a c x y = solve 5 (λ a c p x y →
    (a :+ p :* x) :- (c :+ p :* y) := (a :- c) :+ p :* (x :- y)) refl a c (+ p) x y
    where
    open import Data.Integer.Solver using (module +-*-Solver)
    open +-*-Solver

  init-sub : ∀ {n} (x y : Vec ℤ (suc n)) →
    init (zipWith _-_ x y) ≡ zipWith _-_ (init x) (init y)
  init-sub (a V.∷ V.[]) (c V.∷ V.[]) = refl
  init-sub (a V.∷ x@(u V.∷ xs)) (c V.∷ y@(v V.∷ ys)) = cong ((a - c) V.∷_) (init-sub x y)

  last-sub : ∀ {n} (x y : Vec ℤ (suc n)) →
    last (zipWith _-_ x y) ≡ last x - last y
  last-sub (a V.∷ V.[]) (c V.∷ V.[]) = refl
  last-sub (a V.∷ x@(u V.∷ xs)) (c V.∷ y@(v V.∷ ys)) = last-sub x y

  step-sub : ∀ a c x y → zipWith _-_ (step a x) (step c y) ≡ step (a - c) (zipWith _-_ x y)
  step-sub a c x y = cong₂ V._∷_
    (trans (split a c (last x) (last y)) (cong (λ w → (a - c) + (+ p * w)) (sym (last-sub x y))))
    (sym (init-sub x y))

integer : List (Fin p) → ℤ
integer [] = 0ℤ
integer (i ∷ xs) = (+ toℕ i) + (+ p * integer xs)

evaluate : List (Fin p) → Vec ℤ b
evaluate [] = V.replicate b 0ℤ
evaluate (i ∷ xs) = step (+ toℕ i) (evaluate xs)

node : List (Fin p) → Vec ℤ b
node xs = step 0ℤ (evaluate xs)

private
  int-sub : ∀ ds → integer (map proj₁ ds) - integer (map proj₂ ds) ≡ difference ds
  int-sub [] = refl
  int-sub ((i , j) ∷ ds) = trans (split (+ toℕ i) (+ toℕ j) (integer (map proj₁ ds)) (integer (map proj₂ ds)))
    (cong (λ w → ((+ toℕ i) - (+ toℕ j)) + (+ p * w)) (int-sub ds))

  eval-sub : ∀ ds → zipWith _-_ (evaluate (map proj₁ ds)) (evaluate (map proj₂ ds)) ≡ lift ds
  eval-sub [] = zeros-sub (lift [])
    where
    zeros-sub : ∀ {n} (x : Vec ℤ n) → zipWith _-_ x x ≡ V.replicate n 0ℤ
    zeros-sub V.[] = refl
    zeros-sub (x V.∷ xs) = cong₂ V._∷_ (Z.+-inverseʳ x) (zeros-sub xs)
  eval-sub ((i , j) ∷ ds) = trans
    (step-sub (+ toℕ i) (+ toℕ j) (evaluate (map proj₁ ds)) (evaluate (map proj₂ ds)))
    (cong (step ((+ toℕ i) - (+ toℕ j))) (eval-sub ds))

-- Values are in units of w/b. Equal inputs give infinity on both sides.
node-distance : ∀ (ds : Digits) →
  weight (zipWith _-_ (node (map proj₁ ds)) (node (map proj₂ ds))) ≡
  up (v∞ (integer (map proj₁ ds) - integer (map proj₂ ds)))
node-distance ds = trans (cong weight (trans
  (step-sub 0ℤ 0ℤ (evaluate (map proj₁ ds)) (evaluate (map proj₂ ds)))
  (cong (step 0ℤ) (eval-sub ds))))
  (trans (node-weight ds) (cong (λ z → up (v∞ z)) (sym (int-sub ds))))
