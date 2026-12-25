{-# OPTIONS --safe --without-K #-}
-- Prefix-cut terms when every cut has the same rank (diagonal tensor).
--
-- For the diagonal tensor of rank q every nonempty prefix cut has rank q, so
-- the terms of `Arithmetic.CroftonPrice.cutTerms` are (q , w g) for the gaps g
-- of the ordered sites. Hence the price on a sector is
--   (Σ gaps weight) · log₂ q  =  w(p_last − p_first) · log₂ q
-- when w is additive (`gaps-sum`): the span of the projection times log₂ q.
--
--   cutTerms-const : (∀ x xs → rk (x ∷ xs) ≡ q) →
--                    cutTerms rk w sub pre ps ≡ map (λ g → q , w g) (gaps sub ps)
--   gaps-sum       : Σ gaps = last − head   (telescoping in ℚ²)
--
-- Not proved here: identification with the width convention of the project
-- (Arithmetic.ZonalKernel, CircleIntegralEuclidRad); the sum over sectors of
-- the span weights.
module Arithmetic.CroftonDiagonal where

open import Arithmetic.ConvexSplit using (Point; add; diff)
open import Arithmetic.CroftonPrice using (cutTerms)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

-- Differences of consecutive sites: q − p for p, q adjacent.
gaps : (Point → Point → Point) → List Point → List Point
gaps sub (p ∷ q ∷ ps) = sub q p ∷ gaps sub (q ∷ ps)
gaps sub _            = []

-- A rank function constant on nonempty sets.
ConstRank : (List Point → ℕ) → ℕ → Set
ConstRank rk q = ∀ x xs → rk (x ∷ xs) ≡ q

rk-snoc : ∀ {rk q} → ConstRank rk q → ∀ (pre : List Point) p → rk (pre ++ p ∷ []) ≡ q
rk-snoc c []        p = c p []
rk-snoc c (x ∷ pre) p = c x (pre ++ p ∷ [])

cutTerms-const : ∀ {W : Set} {rk : List Point → ℕ} {q} → ConstRank rk q → (w : Point → W) (sub : Point → Point → Point) (pre ps : List Point) →
  cutTerms rk w sub pre ps ≡ map (λ g → q , w g) (gaps sub ps)
cutTerms-const c w sub pre []            = refl
cutTerms-const c w sub pre (p ∷ [])      = refl
cutTerms-const {rk = rk} {q} c w sub pre (p ∷ q′ ∷ ps) =
  cong₂ {A = ℕ × _} _∷_ (cong (λ r → r , w (sub q′ p)) (rk-snoc {rk} {q} c pre p)) (cutTerms-const {rk = rk} {q} c w sub (pre ++ p ∷ []) (q′ ∷ ps))

-- Sum of points and telescoping of gaps.
sumPts : List Point → Point
sumPts []       = 0ℚ , 0ℚ
sumPts (g ∷ gs) = add g (sumPts gs)

lastOf : Point → List Point → Point
lastOf p []       = p
lastOf p (q ∷ qs) = lastOf q qs

private
  z : ∀ a → 0ℚ + 0ℚ ≡ 0ℚ → a - a ≡ 0ℚ
  z a _ = Q.+-inverseʳ a
  tel : ∀ x q l → (q - x) + (l - q) ≡ l - x
  tel = solve-∀

gaps-sum : ∀ p ps → sumPts (gaps diff (p ∷ ps)) ≡ diff (lastOf p ps) p
gaps-sum (a , b) []                = cong₂ _,_ (sym (Q.+-inverseʳ a)) (sym (Q.+-inverseʳ b))
gaps-sum (a , b) (q ∷ ps) with gaps-sum q ps
... | ih = trans (cong (add (diff q (a , b))) ih) (cong₂ _,_ (tel a (proj₁ q) (proj₁ (lastOf q ps))) (tel b (proj₂ q) (proj₂ (lastOf q ps))))
