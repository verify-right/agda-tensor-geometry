{-# OPTIONS --safe --without-K #-}

-- Enumerating the words of a downset.
--
-- (a) `box F ≈ sumList F allWords`: the sum over all words is a sum over an
--     explicit list.
-- (b) Filtering that list by the decidable predicate `Label` gives
--     `e : Fin m → Word n d` with `Σ≤ F ≈ Σ_i F (e i)`; every label is some `e i`.
-- (c) `e` is injective, hence `δ (e i) (e j) ≈ I i j`.
--
-- Together they turn the kernel identities of `Downset` (sums over labels)
-- into matrix identities over `Fin m`.

open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.LabelEnumeration {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Matrix.Base semiring using (I)
open import Data.Fin.Base as Fin using (Fin)
import Data.Fin.Properties as FP
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.List.Base as List using (List; []; _∷_; _++_; map; concatMap; length; lookup; allFin; tabulate; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-concat⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (Any; here; there; index)
import Data.List.Relation.Unary.Any.Properties as AnyP
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs)
import Data.List.Relation.Unary.AllPairs.Properties as APP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Relation.Binary.Disjoint.Propositional using (Disjoint)
open import Data.Product.Base using (_,_; ∃; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-concatMap⁺; ∈-allFin; ∈-filter⁺; ∈-filter⁻)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (_≤_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)

import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.Any as AnyM
open import Function.Base using (_∘_)
open import Algebra.FoldMap as FoldMap using (IsFoldMap; rules)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Matrix.Determinant R using (box; box-cong)
open import Matrix.Compound R using (Word; δ)
open import Matrix.CauchyBinet R using (term-units-same; term-units-diff)
open import Arithmetic.CompoundTriangular R using (module Downset)

private
  variable n d : ℕ

------------------------------------------------------------------------
-- Sums over lists

sumList : ∀ {A : Set} → (A → Carrier) → List A → Carrier
sumList F [] = 0#
sumList F (x ∷ xs) = F x + sumList F xs

-- `sumList F` satisfies the computation rules of `foldMap F` into the additive monoid, so `Algebra.FoldMap` gives its laws.
private
  sumList-rules : ∀ {A : Set} (F : A → Carrier) → IsFoldMap +-monoid F (sumList F)
  sumList-rules F = rules refl λ _ _ → refl

sumList-cong : ∀ {A : Set} {F G : A → Carrier} (xs : List A) → (∀ x → F x ≈ G x) → sumList F xs ≈ sumList G xs
sumList-cong {F = F} {G} xs e = FoldMap.Laws.cong +-monoid (sumList-rules F) (sumList-rules G) (All.universal e xs)

sumList-++ : ∀ {A : Set} (F : A → Carrier) xs ys → sumList F (xs ++ ys) ≈ sumList F xs + sumList F ys
sumList-++ F = FoldMap.Laws.++-homo +-monoid (sumList-rules F)

sumList-concatMap : ∀ {A B : Set} (F : B → Carrier) (g : A → List B) xs →
  sumList F (concatMap g xs) ≈ sumList (λ a → sumList F (g a)) xs
sumList-concatMap F g [] = refl
sumList-concatMap F g (a ∷ xs) = trans (sumList-++ F (g a) _) (+-congˡ (sumList-concatMap F g xs))

sumList-map : ∀ {A B : Set} (F : B → Carrier) (g : A → B) xs → sumList F (map g xs) ≈ sumList (λ a → F (g a)) xs
sumList-map F g = FoldMap.Laws.unique +-monoid (FoldMap.Laws.map-fusion +-monoid (sumList-rules F) g) (sumList-rules (F ∘ g))

-- A sum over `Fin m` is a sum over the list of its values.
sumList-tabulate : ∀ {A : Set} {m} (F : A → Carrier) (f : Fin m → A) → sumList F (tabulate f) ≈ sum (λ i → F (f i))
sumList-tabulate {m = zero} F f = refl
sumList-tabulate {m = suc m} F f = +-congˡ (sumList-tabulate F (λ i → f (Fin.suc i)))

-- A sum over `Fin (length xs)` is a sum over the list.
sum-lookup : ∀ {A : Set} (F : A → Carrier) (xs : List A) → sum (λ i → F (lookup xs i)) ≈ sumList F xs
sum-lookup F [] = refl
sum-lookup F (x ∷ xs) = +-congˡ (sum-lookup F xs)

------------------------------------------------------------------------
-- (a) All words

allWords : ∀ n d → List (Word n d)
allWords n zero = [] ∷ []
allWords n (suc d) = concatMap (λ a → map (a ∷_) (allWords n d)) (allFin n)

box-allWords : (F : Word n d → Carrier) → box {m = n} {d = d} F ≈ sumList F (allWords n d)
box-allWords {d = zero} F = sym (+-identityʳ _)
box-allWords {n} {d = suc d} F = begin
  sum (λ a → box (λ v → F (a ∷ v)))
    ≈⟨ sum-cong-≋ (λ a → box-allWords (λ v → F (a ∷ v))) ⟩
  sum (λ a → sumList (λ v → F (a ∷ v)) (allWords n d))
    ≈⟨ sym (sumList-tabulate (λ a → sumList (λ v → F (a ∷ v)) (allWords n d)) (λ a → a)) ⟩
  sumList (λ a → sumList (λ v → F (a ∷ v)) (allWords n d)) (allFin n)
    ≈⟨ sumList-cong (allFin n) (λ a → sym (sumList-map F (a ∷_) (allWords n d))) ⟩
  sumList (λ a → sumList F (map (a ∷_) (allWords n d))) (allFin n)
    ≈⟨ sym (sumList-concatMap F _ (allFin n)) ⟩
  sumList F (allWords n (suc d)) ∎

------------------------------------------------------------------------
-- Filtering by a decidable predicate

select : ∀ {A : Set} → Dec A → Carrier
select (yes _) = 1#
select (no _) = 0#

filter-sum : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) (F : A → Carrier) xs →
  sumList F (filter P? xs) ≈ sumList (λ x → select (P? x) * F x) xs
filter-sum P? F [] = refl
filter-sum P? F (x ∷ xs) with P? x
... | yes _ = +-cong (sym (*-identityˡ _)) (filter-sum P? F xs)
... | no _  = trans (filter-sum P? F xs) (sym (trans (+-congʳ (zeroˡ _)) (+-identityˡ _)))

------------------------------------------------------------------------
-- Every word occurs in `allWords`; `allWords` has no repetitions

∈-allWords : (K : Word n d) → K ∈ allWords n d
∈-allWords [] = here P.refl
∈-allWords {n} (a ∷ v) = ∈-concatMap⁺ (λ a → map (a ∷_) (allWords n _)) (AnyM.map (λ { P.refl → ∈-map⁺ (a ∷_) (∈-allWords v) }) (∈-allFin a))

unique-allWords : ∀ n d → Unique (allWords n d)
unique-allWords n zero = All.[] AP.∷ AP.[]
unique-allWords n (suc d) = UP.concat⁺ (AllP.map⁺ (All.universal inner (allFin n))) (APP.map⁺ (AP.map disjoint (UP.allFin⁺ n)))
  where
    g : Fin n → List (Word n (suc d))
    g a = map (a ∷_) (allWords n d)
    inner : ∀ a → Unique (g a)
    inner a = UP.map⁺ (∷-injectiveʳ) (unique-allWords n d)
    disjoint : ∀ {a b} → a ≢ b → Disjoint (g a) (g b)
    disjoint {a} {b} a≢b (p , q) with ∈-map⁻ (a ∷_) p | ∈-map⁻ (b ∷_) q
    ... | _ , _ , P.refl | _ , _ , eq = a≢b (∷-injectiveˡ eq)

------------------------------------------------------------------------
-- On a list without repetitions, `lookup` is injective.
lookup-injective : ∀ {A : Set} {xs : List A} → Unique xs → ∀ {i j} → lookup xs i ≡ lookup xs j → i ≡ j
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {zero} {zero} eq = P.refl
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {zero} {suc j} eq = ⊥-elim (All.lookup ux (∈-lookup j) eq)
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {suc i} {zero} eq = ⊥-elim (All.lookup ux (∈-lookup i) (P.sym eq))
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {suc i} {suc j} eq = P.cong suc (lookup-injective u eq)

------------------------------------------------------------------------
-- The identity matrix as a 0/1 selection

select-I : ∀ {k} {i j : Fin k} (q : Dec (i ≡ j)) → select q ≈ I i j
select-I {i = i} (yes P.refl) = sym (I-same i)
select-I {k} {i} {j} (no ne) = sym (I-off i j ne)

------------------------------------------------------------------------
-- The enumeration of the labels of a downset

module Enumeration {n d : ℕ} (lev : Word n d → ℕ) (H : ℕ) where
  private module D = Downset lev H

  labels : List (Word n d)
  labels = filter D.Label? (allWords n d)

  size : ℕ
  size = length labels

  e : Fin size → Word n d
  e = lookup labels

  -- (b) Sum over the labels = sum over `Fin size`.
  Σ≤-enumerate : (F : Word n d → Carrier) → D.Σ≤ F ≈ sum (λ i → F (e i))
  Σ≤-enumerate F = begin
    D.Σ≤ F
      ≈⟨ D.Σ≤-select F ⟩
    box {m = n} {d = d} (λ K → D.select (D.Label? K) * F K)
      ≈⟨ box-allWords (λ K → D.select (D.Label? K) * F K) ⟩
    sumList (λ K → D.select (D.Label? K) * F K) (allWords n d)
      ≈⟨ sumList-cong (allWords n d) (λ K → *-congʳ (select-agree (D.Label? K))) ⟩
    sumList (λ K → select (D.Label? K) * F K) (allWords n d)
      ≈⟨ sym (filter-sum D.Label? F (allWords n d)) ⟩
    sumList F labels
      ≈⟨ sym (sum-lookup F labels) ⟩
    sum (λ i → F (e i)) ∎
    where
      select-agree : ∀ {A : Set} (q : Dec A) → D.select q ≈ select q
      select-agree (yes _) = refl
      select-agree (no _) = refl

  -- Every label is enumerated.
  covers : ∀ K → D.Label K → ∃ λ i → e i ≡ K
  covers K l = index mem , P.sym (AnyP.lookup-index mem)
    where
      mem : K ∈ labels
      mem = ∈-filter⁺ D.Label? (∈-allWords K) l

  -- Every enumerated word is a label.
  e-label : ∀ i → D.Label (e i)
  e-label i = proj₂ (∈-filter⁻ D.Label? {xs = allWords n d} (∈-lookup {xs = labels} i))

  -- (c) The enumeration has no repetitions.
  e-injective : ∀ {i j} → e i ≡ e j → i ≡ j
  e-injective = lookup-injective (UP.filter⁺ D.Label? (unique-allWords n d))

  -- Kronecker delta of `Fin size`.
  δ-dec : ∀ {A : Set} → Dec A → Carrier
  δ-dec = select

  δ-e : ∀ i j → δ (e i) (e j) ≈ select (i FP.≟ j)
  δ-e i j = go (i FP.≟ j)
    where
      go : (q : Dec (i ≡ j)) → δ (e i) (e j) ≈ select q
      go (yes P.refl) = term-units-same (e i)
      go (no ne) = term-units-diff (e i) (e j) (λ eq → ne (e-injective eq))

  -- The Kronecker delta of the enumerated words is the identity matrix.
  δ-e-I : ∀ i j → δ (e i) (e j) ≈ I i j
  δ-e-I i j = trans (δ-e i j) (select-I {i = i} {j = j} (i FP.≟ j))
