{-# OPTIONS --safe --without-K #-}
-- Type of a tensor product: the sorted list of pairwise grade sums.
--
-- For lists a (rank m) and b (rank n) of grades, `pairSums a b` lists aᵢ + bₖ for all i, k (rows i, columns k) and
-- `tensorType a b` is its decreasing sort.  The grades of a tensor product of filtered modules add, so this is the
-- type of F₁ ⊗ F₂ when F₁, F₂ have types a, b (Cornut–Peche Irissarry §1.5; the identification with actual
-- filtrations is not proved here).
--   `tensorType-decreasing`, `tensorType-length`  (m·n entries),
--   `tensorType-total`:  T (a ⊗ b) = n·T a + m·T b   (degree of a tensor product),
--   `pairSums-comm`, `tensorType-comm`:  symmetry up to permutation, `pairSums-assoc`: associativity (equality of lists), `pairSums-↭ˡ`, `pairSums-↭ʳ`, `tensorType-assoc` (up to permutation; two decreasing lists that are permutations are equal as value sequences).
module Arithmetic.TensorType where

open import Algebra.FormalSums using (module Product; module FormalSums)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; cartesianProductWith)
import Data.List.Properties as LPr
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (T; T-++; length-++)
open import Arithmetic.SortedConcat using (Decreasing; module S; T-↭)

pairSums : List ℤ → List ℤ → List ℤ
pairSums = cartesianProductWith _+_

tensorType : List ℤ → List ℤ → List ℤ
tensorType a b = S.sort (pairSums a b)

tensorType-decreasing : ∀ a b → Decreasing (tensorType a b)
tensorType-decreasing a b = S.sort-↗ (pairSums a b)

private
  T-shift : ∀ x b → T (map (λ z → x + z) b) ≡ + length b * x + T b
  T-shift x [] = PE.sym (ZP.+-identityʳ _)
  T-shift x (y ∷ b) = PE.trans (PE.cong (λ t → (x + y) + t) (T-shift x b)) (lemma (+ length b) x y (T b))
    where lemma : ∀ k x y t → (x + y) + (k * x + t) ≡ (+ 1 + k) * x + (y + t)
          lemma = solve-∀

T-pairSums : ∀ a b → T (pairSums a b) ≡ + length b * T a + + length a * T b
T-pairSums [] b = PE.sym (PE.trans (PE.cong (λ u → u + + 0 * T b) (ZP.*-zeroʳ (+ length b))) (ZP.+-identityˡ _))
T-pairSums (x ∷ a) b =
  PE.trans (T-++ (map (λ z → x + z) b) (pairSums a b))
    (PE.trans (PE.cong₂ _+_ (T-shift x b) (T-pairSums a b)) (lemma (+ length b) (+ length a) x (T a) (T b)))
  where lemma : ∀ k l x ta tb → (k * x + tb) + (k * ta + l * tb) ≡ k * (x + ta) + (+ 1 + l) * tb
        lemma = solve-∀

tensorType-total : ∀ a b → T (tensorType a b) ≡ + length b * T a + + length a * T b
tensorType-total a b = PE.trans (T-↭ (S.sort-↭ (pairSums a b))) (T-pairSums a b)

length-pairSums : ∀ a b → length (pairSums a b) ≡ length a ℕ.* length b
length-pairSums = Product.length-prod _+_

tensorType-length : ∀ a b → length (tensorType a b) ≡ length a ℕ.* length b
tensorType-length a b = PE.trans (↭-length (S.sort-↭ (pairSums a b))) (length-pairSums a b)

-- Symmetry up to permutation.
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties as ↭P

private module P = FormalSums ZP.+-0-isMonoid

pairSums-comm : ∀ a b → pairSums a b ↭ pairSums b a
pairSums-comm = P.⊛-comm ZP.+-comm

tensorType-comm : ∀ a b → tensorType a b ↭ tensorType b a
tensorType-comm a b = ↭-trans (S.sort-↭ (pairSums a b))
  (↭-trans (pairSums-comm a b) (↭-sym (S.sort-↭ (pairSums b a))))

-- Associativity (equality of lists).
pairSums-assoc : ∀ a b c → pairSums (pairSums a b) c ≡ pairSums a (pairSums b c)
pairSums-assoc = P.⊛-assoc

-- Compatibility with permutations; associativity of the sorted type up to permutation.
pairSums-↭ˡ : ∀ {a a′} b → a ↭ a′ → pairSums a b ↭ pairSums a′ b
pairSums-↭ˡ = Product.prod-↭ˡ _+_

pairSums-↭ʳ : ∀ a {b b′} → b ↭ b′ → pairSums a b ↭ pairSums a b′
pairSums-↭ʳ = Product.prod-↭ʳ _+_

tensorType-assoc : ∀ a b c → tensorType (tensorType a b) c ↭ tensorType a (tensorType b c)
tensorType-assoc a b c = ↭-trans (S.sort-↭ (pairSums (tensorType a b) c))
  (↭-trans (pairSums-↭ˡ c (S.sort-↭ (pairSums a b)))
    (↭-trans (↭-reflexive (pairSums-assoc a b c))
      (↭-trans (pairSums-↭ʳ a (↭-sym (S.sort-↭ (pairSums b c))))
               (↭-sym (S.sort-↭ (pairSums a (tensorType b c)))))))
