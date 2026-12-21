{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, alternative argument for Theorem 7.7.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
-- The centre is the first leg. It holds the combined labels of the leaves.
-- Applying the row of tensor entries there leaves a singleton centre.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.StarRestriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Base using (Fin; combine; remQuot; zero)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R hiding (_·_)
open import Tensor.Restriction R using (Restricts; restricts)
open import Arithmetic.SquareWireDelta semiring using (I-combine)

size : Shape → ℕ
size [] = 1
size (d ∷ ds) = d · size ds

encode : ∀ ds → Index ds → Fin (size ds)
encode [] tt = zero
encode (d ∷ ds) (i , is) = combine i (encode ds is)

decode : ∀ ds → Fin (size ds) → Index ds
decode [] _ = tt
decode (d ∷ ds) j = proj₁ p , decode ds (proj₂ p)
  where p = remQuot {d} (size ds) j

recover : ∀ ds i → decode ds (encode ds i) E.≡ i
recover [] tt = E.refl
recover (d ∷ ds) (i , is) = E.trans
  (E.cong (λ p → proj₁ p , decode ds (proj₂ p)) (remQuot-combine i (encode ds is)))
  (E.cong (i ,_) (recover ds is))

star : ∀ ds → Tensor (size ds ∷ ds)
star ds (j , i) = I (encode ds i) j

-- Splitting off one leaf factors the star into a wire and the smaller star.
peel : ∀ d ds (j i : Fin d) k is →
  star (d ∷ ds) (combine j k , i , is) ≈ I i j * star ds (k , is)
peel d ds j i k is = I-combine i j (encode ds is) k

extend : ∀ {ds} → Tensor ds → Tensor (1 ∷ ds)
extend T (_ , i) = T i

prepare : ∀ {ds} (T : Tensor ds) → Restricts (star ds) (extend T)
prepare {ds} T = restricts (row ∷ idMaps ds) witness′
  where
  row : Matrix 1 (size ds)
  row _ j = T (decode ds j)

  witness′ : act (row ∷ idMaps ds) (star ds) ≈ᵗ extend T
  witness′ (zero , i) = trans (sum-cong-≋ λ j →
    trans (*-cong refl (act-id ds (λ is → star ds (j , is)) i))
      (*-comm (row zero j) (star ds (j , i))))
    (trans (delta-left (encode ds i) (row zero)) (reflexive (E.cong T (recover ds i))))

open import Tensor.Zero R using (IsZero)
open import Relation.Nullary using (¬_)

module Prices {p o} {P : Set p} (_≤_ : P → P → Set o)
  (transitive : ∀ {a b d} → a ≤ b → b ≤ d → a ≤ d)
  (price : ∀ {ds} → Tensor ds → P)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
    Restricts S T → ¬ IsZero T → price T ≤ price S)
  (erase : ∀ {ds} (T : Tensor ds) → price T ≤ price (extend T)) where

  upper : ∀ {ds} (T : Tensor ds) → ¬ IsZero T → price T ≤ price (star ds)
  upper T nz = transitive (erase T)
    (kept (prepare T) (λ z → nz (λ i → z (zero , i))))
