{-# OPTIONS --safe --without-K #-}
-- Reordering and blocking factors for an admissible functional, over a coarser relation.
--
-- Problem.  `Tensor.AdmissibleRegrouping` states its laws up to the relation ≈ of
-- `AdmissibleFunctional`, and ≈ must satisfy `⊞-cong`.  For flattening rank the laws hold
-- only up to row and column permutations (the Kronecker product commutes up to the perfect
-- shuffle), and "equal up to independent permutations" is not closed under sums, so it
-- cannot be ≈.  See `Tensor.KroneckerShuffle` and `Tensor.RankPermutation`.
--
-- Remedy.  `Regrouping∼` carries its own equivalence ∼ on each `Pow n`, coarser than ≈,
-- under which F is invariant and ⊗ is congruent in both arguments.  No ⊞ appears, so
-- `⊞-cong` is not needed.  The proofs follow `Tensor.AdmissibleRegrouping`: the same
-- statements hold with ∼ in place of ≈, because they use only the transitive closure of
-- the laws below and `mul`, `unit-F`.
--
-- Results (for a `Regrouping∼`): `prod-↭`, `F-↭`, `F-++`, `word-bound`, as in
-- `Tensor.AdmissibleRegrouping`.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleRegrouping2 (A : AdmissibleFunctional) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; *-mono-≤)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map; replicate; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Product.Base using (Σ; _,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst) renaming (refl to ≡-refl)
open import Relation.Binary.Structures using (IsEquivalence)
open import Tensor.BlockSort using (blockList; counts; sort-↭)

open AdmissibleFunctional A

record Regrouping∼ : Set₁ where
  infix 4 _∼_
  field
    _∼_      : ∀ {n} → Pow n → Pow n → Set
    ∼-equiv  : ∀ {n} → IsEquivalence (_∼_ {n})
    ≈⇒∼      : ∀ {n} {S T : Pow n} → S ≈ T → S ∼ T
    F-∼      : ∀ {n} {S T : Pow n} → S ∼ T → F S ≡ F T
    ⊗-congˡ∼ : ∀ {n m} {S S′ : Pow n} {U : Pow m} → S ∼ S′ → S ⊗ U ∼ S′ ⊗ U
    ⊗-congʳ∼ : ∀ {n m} (S : Pow n) {U U′ : Pow m} → U ∼ U′ → S ⊗ U ∼ S ⊗ U′
    comm₁    : ∀ (x y : Pow 1) → x ⊗ y ∼ y ⊗ x
    assoc₁   : ∀ (x : Pow 1) {m l} (P : Pow m) (Q : Pow l) → (x ⊗ P) ⊗ Q ∼ x ⊗ (P ⊗ Q)
    unitˡ    : ∀ {m} (P : Pow m) → unit ⊗ P ∼ P

module _ (Rg : Regrouping∼) where
  open Regrouping∼ Rg
  private module E {n} = IsEquivalence (∼-equiv {n})

  -- ∼ across gradings: equal after transport along the equality of the degrees.
  infix 4 _≋_
  _≋_ : ∀ {n m} → Pow n → Pow m → Set
  _≋_ {n} {m} S T = Σ (n ≡ m) (λ e → subst Pow e S ∼ T)

  ∼→≋ : ∀ {n} {S T : Pow n} → S ∼ T → S ≋ T
  ∼→≋ p = ≡-refl , p

  ≋-trans : ∀ {n m l} {S : Pow n} {T : Pow m} {U : Pow l} → S ≋ T → T ≋ U → S ≋ U
  ≋-trans (≡-refl , p) (≡-refl , q) = ≡-refl , E.trans p q

  ≋-congʳ : ∀ {n m l} (S : Pow n) {U : Pow m} {U′ : Pow l} → U ≋ U′ → S ⊗ U ≋ S ⊗ U′
  ≋-congʳ S (≡-refl , p) = ≡-refl , ⊗-congʳ∼ S p

  F-≋ : ∀ {n m} {S : Pow n} {T : Pow m} → S ≋ T → F S ≡ F T
  F-≋ (≡-refl , p) = F-∼ p

  swap-front : ∀ (x y : Pow 1) {m} (z : Pow m) → x ⊗ (y ⊗ z) ∼ y ⊗ (x ⊗ z)
  swap-front x y z =
    E.trans (E.sym (assoc₁ x y z)) (E.trans (⊗-congˡ∼ (comm₁ x y)) (assoc₁ y x z))

  prod : (xs : List (Pow 1)) → Pow (length xs)
  prod []       = unit
  prod (x ∷ xs) = x ⊗ prod xs

  prod-↭ : ∀ {xs ys} → xs ↭ ys → prod xs ≋ prod ys
  prod-↭ refl       = ∼→≋ E.refl
  prod-↭ (prep x p) = ≋-congʳ x (prod-↭ p)
  prod-↭ (swap {xs} {ys} x y p) =
    ≋-trans (≋-congʳ x (≋-congʳ y (prod-↭ p))) (∼→≋ (swap-front x y (prod ys)))
  prod-↭ (trans p q) = ≋-trans (prod-↭ p) (prod-↭ q)

  F-↭ : ∀ {xs ys} → xs ↭ ys → F (prod xs) ≡ F (prod ys)
  F-↭ p = F-≋ (prod-↭ p)

  prod-++ : ∀ xs ys → prod xs ⊗ prod ys ≋ prod (xs ++ ys)
  prod-++ []       ys = ∼→≋ (unitˡ (prod ys))
  prod-++ (x ∷ xs) ys = ≋-trans (∼→≋ (assoc₁ x (prod xs) (prod ys))) (≋-congʳ x (prod-++ xs ys))

  F-++ : ∀ xs ys → F (prod (xs ++ ys)) ≤ F (prod xs) * F (prod ys)
  F-++ xs ys = ≤-trans (≤-reflexive (sym (F-≋ (prod-++ xs ys)))) (mul (prod xs) (prod ys))

  blocks : ∀ {m} → (Fin m → Pow 1) → (Fin m → ℕ) → ℕ
  blocks {zero}  S c = 1
  blocks {suc m} S c = F (prod (replicate (c zero) (S zero))) * blocks (S ∘ suc) (c ∘ suc)

  block-list-bound : ∀ {m} (S : Fin m → Pow 1) (c : Fin m → ℕ) →
    F (prod (blockList S c)) ≤ blocks S c
  block-list-bound {zero}  S c = unit-F
  block-list-bound {suc m} S c =
    ≤-trans (F-++ (replicate (c zero) (S zero)) (blockList (S ∘ suc) (c ∘ suc)))
            (*-mono-≤ (≤-refl {F (prod (replicate (c zero) (S zero)))})
                      (block-list-bound (S ∘ suc) (c ∘ suc)))

  word-bound : ∀ {m} (S : Fin m → Pow 1) (w : List (Fin m)) →
    F (prod (map S w)) ≤ blocks S (counts w)
  word-bound S w =
    ≤-trans (≤-reflexive (F-↭ (sort-↭ S w))) (block-list-bound S (counts w))
