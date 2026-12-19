{-# OPTIONS --safe --without-K #-}
-- Transverse pairing of a type with a decreasing weight list, and Cornut's Theorem 10 numerical step.
--
-- For lists μ, z of equal length put the transverse (anti-sorted) pairing
--     tr μ z = Σᵢ μᵢ · z_{n+1−i} = W (reverse z) μ.
-- `opp z` (reverse and negate) is decreasing when z is (`opp-decreasing`), and W (opp z) μ = − tr μ z (`W-opp`).
-- Hence, by summation by parts (`Arithmetic.AbelMajorization.weights-mono`),
--     ν ≼ μ  ⇒  tr μ z ≤ tr ν z      for decreasing z                (`tr-anti`):
-- pairing a more spread type μ with the reversed weights gives a smaller value.
-- This is the numerical core of Cornut, Mazur's inequality and Laffaille's theorem, Theorem 10; the geometric
-- identification of tr with the transverse pairing of a cocharacter is not part of this module.
module Arithmetic.TransversePairing where

open import Data.List.Base using (List; []; _∷_; _++_; length; reverse; map)
import Data.List.Properties as LPr
open import Data.Integer.Base as ℤ using (ℤ; _+_; _*_; -_; _≤_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Linked.Properties as LP
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (_≼_; opp; length-opp; T; P; excess-tail)
open import Arithmetic.SortedConcat using (Decreasing)
open import Arithmetic.AbelMajorization using (W; Tails; weights-mono)

private
  R : ℤ → ℤ → Set
  R a b = b ≤ a
  R-trans : ∀ {a b c} → R a b → R b c → R a c
  R-trans ab bc = ZP.≤-trans bc ab

All-opp : ∀ {Q Q′ : ℤ → Set} → (∀ {y} → Q y → Q′ (- y)) → ∀ {xs} → All Q xs → All Q′ (opp xs)
All-opp f [] = []
All-opp f (q ∷ qs) = AllP.++⁺ (All-opp f qs) (f q ∷ [])

opp-AllPairs : ∀ {xs} → AllPairs R xs → AllPairs R (opp xs)
opp-AllPairs [] = []
opp-AllPairs {x ∷ xs} (px ∷ pxs) =
  APP.++⁺ (opp-AllPairs pxs) ([] ∷ [])
    (All-opp (λ {y} (h : R x y) → (ZP.neg-mono-≤ h ∷ [])) px)

opp-decreasing : ∀ {z} → Decreasing z → Decreasing (opp z)
opp-decreasing d = LP.AllPairs⇒Linked (opp-AllPairs (LP.Linked⇒AllPairs R-trans d))

opp-map : ∀ xs → opp xs ≡ map -_ (reverse xs)
opp-map [] = PE.refl
opp-map (x ∷ xs) = PE.trans (PE.cong (_++ (- x) ∷ []) (opp-map xs))
  (PE.trans (PE.sym (LPr.map-++ -_ (reverse xs) (x ∷ [])))
            (PE.cong (map -_) (PE.sym (LPr.unfold-reverse x xs))))

W-neg : ∀ s xs → W (map -_ s) xs ≡ - W s xs
W-neg [] xs = PE.refl
W-neg (s ∷ ss) [] = PE.refl
W-neg (s ∷ ss) (x ∷ xs) = PE.trans (PE.cong (λ t → - s * x + t) (W-neg ss xs)) (lemma s x (W ss xs))
  where lemma : ∀ a b c → - a * b + - c ≡ - (a * b + c)
        lemma = solve-∀

-- Transverse pairing of μ with z.
tr : List ℤ → List ℤ → ℤ
tr μ z = W (reverse z) μ

W-opp : ∀ z μ → W (opp z) μ ≡ - tr μ z
W-opp z μ = PE.trans (PE.cong (λ s → W s μ) (opp-map z)) (W-neg (reverse z) μ)

negflip : ∀ {a b : ℤ} → - a ≤ - b → b ≤ a
negflip {a} {b} h = ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.neg-involutive b)))
  (ZP.≤-trans (ZP.neg-mono-≤ h) (ZP.≤-reflexive (ZP.neg-involutive a)))

-- Cornut Theorem 10, numerical step.
tr-anti : ∀ {ν μ z} → ν ≼ μ → length z ≡ length ν → Decreasing z → tr μ z ≤ tr ν z
tr-anti {ν} {μ} {z} (lνμ , tot , pre) lz dz =
  negflip (ZP.≤-trans (ZP.≤-reflexive (PE.sym (W-opp z ν)))
    (ZP.≤-trans (weights-mono (opp z) ν μ lνμ (PE.trans (length-opp z) lz) (opp-decreasing dz) tot tails)
      (ZP.≤-reflexive (W-opp z μ))))
  where
  tails : Tails ν μ
  tails k = proj₁ (excess-tail tot k) (pre k)
