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

open import Data.List.Base using (List; []; _∷_; _++_; length; map)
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
pairSums [] b = []
pairSums (x ∷ a) b = map (λ z → x + z) b ++ pairSums a b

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
length-pairSums [] b = PE.refl
length-pairSums (x ∷ a) b = PE.trans (length-++ (map (λ z → x + z) b) (pairSums a b))
  (PE.cong₂ ℕ._+_ (LPr.length-map (λ z → x + z) b) (length-pairSums a b))

tensorType-length : ∀ a b → length (tensorType a b) ≡ length a ℕ.* length b
tensorType-length a b = PE.trans (↭-length (S.sort-↭ (pairSums a b))) (length-pairSums a b)

-- Symmetry up to permutation.
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties as ↭P

private
  pairSums-nil : ∀ a → pairSums a [] ≡ []
  pairSums-nil [] = PE.refl
  pairSums-nil (x ∷ a) = pairSums-nil a

  shuffle : ∀ (A B C : List ℤ) → A ++ (B ++ C) ↭ B ++ (A ++ C)
  shuffle A B C = ↭-trans (↭-reflexive (PE.sym (LPr.++-assoc A B C)))
    (↭-trans (↭P.++⁺ʳ C (↭P.++-comm A B)) (↭-reflexive (LPr.++-assoc B A C)))

  -- column insertion: pairSums a (y ∷ b) ↭ map (· + y) a ++ pairSums a b
  cons-right : ∀ a y b → pairSums a (y ∷ b) ↭ map (λ x → x + y) a ++ pairSums a b
  cons-right [] y b = ↭-refl
  cons-right (x ∷ a) y b =
    prep (x + y) (↭-trans (↭P.++⁺ˡ (map (λ z → x + z) b) (cons-right a y b))
      (shuffle (map (λ z → x + z) b) (map (λ z → z + y) a) (pairSums a b)))

  map-comm : ∀ y a → map (λ z → z + y) a ≡ map (λ z → y + z) a
  map-comm y [] = PE.refl
  map-comm y (z ∷ a) = PE.cong₂ _∷_ (ZP.+-comm z y) (map-comm y a)

pairSums-comm : ∀ a b → pairSums a b ↭ pairSums b a
pairSums-comm a [] = ↭-reflexive (pairSums-nil a)
pairSums-comm a (y ∷ b) = ↭-trans (cons-right a y b)
  (↭-trans (↭P.++⁺ˡ (map (λ z → z + y) a) (pairSums-comm a b)) (↭-reflexive (PE.cong (_++ pairSums b a) (map-comm y a))))

tensorType-comm : ∀ a b → tensorType a b ↭ tensorType b a
tensorType-comm a b = ↭-trans (S.sort-↭ (pairSums a b))
  (↭-trans (pairSums-comm a b) (↭-sym (S.sort-↭ (pairSums b a))))

-- Associativity (equality of lists).
private
  ps-++ : ∀ A B c → pairSums (A ++ B) c ≡ pairSums A c ++ pairSums B c
  ps-++ [] B c = PE.refl
  ps-++ (x ∷ A) B c = PE.trans (PE.cong (map (λ z → x + z) c ++_) (ps-++ A B c)) (PE.sym (LPr.++-assoc (map (λ z → x + z) c) (pairSums A c) (pairSums B c)))

  map-add : ∀ x y c → map (λ z → x + z) (map (λ z → y + z) c) ≡ map (λ z → (x + y) + z) c
  map-add x y [] = PE.refl
  map-add x y (z ∷ c) = PE.cong₂ _∷_ (PE.sym (ZP.+-assoc x y z)) (map-add x y c)

  ps-map : ∀ x b c → pairSums (map (λ z → x + z) b) c ≡ map (λ z → x + z) (pairSums b c)
  ps-map x [] c = PE.refl
  ps-map x (y ∷ b) c = PE.trans (PE.cong ((map (λ z → (x + y) + z) c) ++_) (ps-map x b c))
    (PE.sym (PE.trans (LPr.map-++ (λ z → x + z) (map (λ z → y + z) c) (pairSums b c))
                      (PE.cong (_++ map (λ z → x + z) (pairSums b c)) (map-add x y c))))

pairSums-assoc : ∀ a b c → pairSums (pairSums a b) c ≡ pairSums a (pairSums b c)
pairSums-assoc [] b c = PE.refl
pairSums-assoc (x ∷ a) b c =
  PE.trans (ps-++ (map (λ z → x + z) b) (pairSums a b) c)
    (PE.cong₂ _++_ (ps-map x b c) (pairSums-assoc a b c))

-- Compatibility with permutations; associativity of the sorted type up to permutation.
open import Data.List.Relation.Binary.Permutation.Propositional using ()
  renaming (refl to ↭refl; swap to ↭swap; trans to ↭trans; prep to ↭prep)

pairSums-↭ˡ : ∀ {a a′} b → a ↭ a′ → pairSums a b ↭ pairSums a′ b
pairSums-↭ˡ b ↭refl = ↭-refl
pairSums-↭ˡ b (↭prep x p) = ↭P.++⁺ˡ (map (λ z → x + z) b) (pairSums-↭ˡ b p)
pairSums-↭ˡ b (↭swap x y p) =
  ↭-trans (↭P.++⁺ˡ (map (λ z → x + z) b) (↭P.++⁺ˡ (map (λ z → y + z) b) (pairSums-↭ˡ b p)))
          (shuffle (map (λ z → x + z) b) (map (λ z → y + z) b) _)
pairSums-↭ˡ b (↭trans p q) = ↭-trans (pairSums-↭ˡ b p) (pairSums-↭ˡ b q)

pairSums-↭ʳ : ∀ a {b b′} → b ↭ b′ → pairSums a b ↭ pairSums a b′
pairSums-↭ʳ a p = ↭-trans (pairSums-comm a _) (↭-trans (pairSums-↭ˡ a p) (pairSums-comm _ a))

tensorType-assoc : ∀ a b c → tensorType (tensorType a b) c ↭ tensorType a (tensorType b c)
tensorType-assoc a b c = ↭-trans (S.sort-↭ (pairSums (tensorType a b) c))
  (↭-trans (pairSums-↭ˡ c (S.sort-↭ (pairSums a b)))
    (↭-trans (↭-reflexive (pairSums-assoc a b c))
      (↭-trans (pairSums-↭ʳ a (↭-sym (S.sort-↭ (pairSums b c))))
               (↭-sym (S.sort-↭ (pairSums a (tensorType b c)))))))
