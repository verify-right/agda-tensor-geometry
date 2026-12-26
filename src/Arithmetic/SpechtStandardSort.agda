{-# OPTIONS --safe --without-K #-}
-- The Gram determinant of a list of standard tableaux is positive; the list needs no sortedness hypothesis.
--
-- `Arithmetic.SpechtGramNonzero.det-G-positive` assumes that the tableaux t₀, …, t_{m−1} are listed in strictly
-- increasing lex order of ρ_t (`Sorted`). Here the order is produced. A list of standard tableaux without
-- repetition is sorted by the lex rank of ρ_t (merge sort of the standard library, key `rank ∘ ρ`).
-- The ranks are pairwise different, because ρ is injective on standard tableaux (`rho-injective`), so the
-- sorted list is strictly increasing, and `Sorted` holds. The sorted list is a permutation of the input.
--
-- Result (`std-det-G-positive`). For every list `ts` of pairwise different standard tableaux of shape a × k, the
-- Gram matrix of the polytabloids v_t, t ∈ sort ts, has positive determinant. Taking `ts` to be a list
-- of all standard tableaux (`complete`) gives the Gram determinant of the whole standard basis of the Specht module.
-- This module does not construct the list of all standard tableaux; it is a parameter.
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SpechtStandardSort where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.List.Base as List using (List; []; _∷_; length; lookup)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Linked.Properties using (Linked⇒AllPairs)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭⇒↭ₛ)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (Any-resp-↭)
import Data.List.Relation.Binary.Permutation.Setoid.Properties as SP
open import Data.List.Sort.Base using (SortingAlgorithm)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (+_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
import Relation.Binary.Construct.On as On

open import Tensor.WordBasis using (Word; wenum-wix)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector
open import Arithmetic.SpechtLeading using (_<ˡ_; lex-first; first-diff; rank; <ˡ⇒rank<; Sorted)
open import Arithmetic.SpechtStandard
import Arithmetic.SpechtGramNonzero as Gram
import Data.Integer.Properties as Z
open import Matrix.Determinant Z.+-*-commutativeRing using (det)

------------------------------------------------------------------------
-- List helpers

all-lookup : ∀ {A : Set} {P : A → Set} {xs : List A} → All P xs → ∀ i → P (lookup xs i)
all-lookup (p ∷ ps) zero = p
all-lookup (p ∷ ps) (suc i) = all-lookup ps i

lookup-pairs : ∀ {A : Set} {R : A → A → Set} {xs : List A} → AllPairs R xs →
  ∀ (i j : Fin (length xs)) → i < j → R (lookup xs i) (lookup xs j)
lookup-pairs (px ∷ ps) zero (suc j) _ = all-lookup px j
lookup-pairs (px ∷ ps) (suc i) (suc j) (ℕ.s≤s i<j) = lookup-pairs ps i j i<j

all-zip : ∀ {A : Set} {P Q R : A → Set} {xs : List A} → (∀ {x} → P x → Q x → R x) → All P xs → All Q xs → All R xs
all-zip f [] [] = []
all-zip f (p ∷ ps) (q ∷ qs) = f p q ∷ all-zip f ps qs

pairs-zip : ∀ {A : Set} {R S T : A → A → Set} {xs : List A} → (∀ {x y} → R x y → S x y → T x y) →
  AllPairs R xs → AllPairs S xs → AllPairs T xs
pairs-zip f [] [] = []
pairs-zip f (p ∷ ps) (q ∷ qs) = all-zip f p q ∷ pairs-zip f ps qs

pairs-map : ∀ {A : Set} {R S : A → A → Set} {xs : List A} → (∀ {x y} → R x y → S x y) → AllPairs R xs → AllPairs S xs
pairs-map f [] = []
pairs-map f (p ∷ ps) = All.map f p ∷ pairs-map f ps

index-of : ∀ {A : Set} {x : A} {xs : List A} → Any (x ≡_) xs → Σ (Fin (length xs)) (λ i → lookup xs i ≡ x)
index-of (here refl) = zero , refl
index-of (there p) with index-of p
... | i , e = suc i , e

------------------------------------------------------------------------
-- Sorting by a natural-number key

module ByKey {A : Set} (key : A → ℕ) where
  open import Data.List.Sort.MergeSort (On.decTotalOrder NP.≤-decTotalOrder key) using (mergeSort)
  open SortingAlgorithm mergeSort using (sort; sort-↭; sort-↗) public

  -- Keys pairwise different ⇒ the sorted list has strictly increasing keys.
  sort-strict : ∀ xs → AllPairs (λ x y → ¬ key x ≡ key y) xs → AllPairs (λ x y → key x ℕ.< key y) (sort xs)
  sort-strict xs diff =
    pairs-zip (λ l n → NP.≤∧≢⇒< l n) (Linked⇒AllPairs NP.≤-trans (sort-↗ xs)) diff′
    where
    diff′ : AllPairs (λ x y → ¬ key x ≡ key y) (sort xs)
    diff′ = SP.AllPairs-resp-↭ (≡.setoid A) (λ ne e → ne (sym e)) ((λ { refl z → z }) , (λ { refl z → z }))
              (↭⇒↭ₛ (↭-sym (sort-↭ xs))) diff

------------------------------------------------------------------------
-- Words are compared by lex rank

module _ {a d : ℕ} where
  open import Data.Vec.Properties using (≡-dec)
  open import Data.Fin.Properties using (_≟_; <-cmp; toℕ-injective)
  open import Relation.Nullary using (yes; no)
  open import Data.Vec.Base using () renaming (lookup to vlookup)

  rank-injective : ∀ {u v : Word a d} → rank u ≡ rank v → u ≡ v
  rank-injective {u} {v} e = trans (sym (wenum-wix u)) (trans (cong (wenum _) (toℕ-injective e)) (wenum-wix v))
    where open import Tensor.WordBasis using (wenum)

  lex-cmp : ∀ (u v : Word a d) → u ≡ v ⊎ (u <ˡ v ⊎ v <ˡ u)
  lex-cmp u v with ≡-dec _≟_ u v
  ... | yes eq = inj₁ eq
  ... | no ne with first-diff u v ne
  ...   | p , below , neq with <-cmp (vlookup u p) (vlookup v p)
  ...     | tri< lt _ _ = inj₂ (inj₁ (lex-first u v p below lt))
  ...     | tri≈ _ e _ = ⊥-elim (neq e)
  ...     | tri> _ _ gt = inj₂ (inj₂ (lex-first v u p (λ q q<p → sym (below q q<p)) gt))

  rank<⇒<ˡ : ∀ {u v : Word a d} → rank u ℕ.< rank v → u <ˡ v
  rank<⇒<ˡ {u} {v} lt with lex-cmp u v
  ... | inj₁ refl = ⊥-elim (NP.<-irrefl refl lt)
  ... | inj₂ (inj₁ l) = l
  ... | inj₂ (inj₂ l) = ⊥-elim (NP.<-asym lt (<ˡ⇒rank< l))

------------------------------------------------------------------------
-- Standard tableaux without repetition

module _ (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts) where
  open ByKey {StdTab a k} (λ t → rank (rho a k (tab t)))

  -- The sorted list and the family it defines.
  sorted : List (StdTab a k)
  sorted = sort ts

  m : ℕ
  m = length sorted

  family : Fin m → _
  family i = tab (lookup sorted i)

  private
    strict : AllPairs (λ s t → rank (rho a k (tab s)) ℕ.< rank (rho a k (tab t))) sorted
    strict = sort-strict ts (pairs-map (λ {s} {t} ne e → ne (rho-injective s t (rank-injective e))) nodup)

  family-column-increasing : ∀ i → ColumnIncreasing a k (family i)
  family-column-increasing i = col-inc (lookup sorted i)

  family-sorted : Sorted a k m family
  family-sorted i j i<j = rank<⇒<ˡ (lookup-pairs strict i j i<j)

  -- ρ is injective on the family, as `S-Ind` requires.
  family-ρ-injective : ∀ i j → rho a k (family i) ≡ rho a k (family j) → i ≡ j
  family-ρ-injective i j e with Data.Fin.Properties.<-cmp i j
    where import Data.Fin.Properties
  ... | tri< i<j _ _ = ⊥-elim (NP.<-irrefl (cong rank e) (<ˡ⇒rank< (family-sorted i j i<j)))
  ... | tri≈ _ eq _ = eq
  ... | tri> _ _ j<i = ⊥-elim (NP.<-irrefl (cong rank (sym e)) (<ˡ⇒rank< (family-sorted j i j<i)))

  -- Every tableau of the input list occurs in the family.
  complete : ∀ t → Any (t ≡_) ts → Σ (Fin m) (λ i → lookup sorted i ≡ t)
  complete t p = index-of (Any-resp-↭ (↭-sym (sort-↭ ts)) p)

  -- The Gram determinant of the polytabloids of the listed tableaux is positive.
  std-det-G-positive : + 0 ZB.< det (Gram.G a k m family family-column-increasing family-sorted)
  std-det-G-positive = Gram.det-G-positive a k m family family-column-increasing family-sorted
