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
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-concatMap⁺; ∈-allFin)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (_≤_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)

import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.Any as AnyM
open import Relation.Nullary.Negation using (contradiction)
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

sumList-cong : ∀ {A : Set} {F G : A → Carrier} (xs : List A) → (∀ x → F x ≈ G x) → sumList F xs ≈ sumList G xs
sumList-cong [] e = refl
sumList-cong (x ∷ xs) e = +-cong (e x) (sumList-cong xs e)

sumList-++ : ∀ {A : Set} (F : A → Carrier) xs ys → sumList F (xs ++ ys) ≈ sumList F xs + sumList F ys
sumList-++ F [] ys = sym (+-identityˡ _)
sumList-++ F (x ∷ xs) ys = trans (+-congˡ (sumList-++ F xs ys)) (sym (+-assoc _ _ _))

sumList-concatMap : ∀ {A B : Set} (F : B → Carrier) (g : A → List B) xs →
  sumList F (concatMap g xs) ≈ sumList (λ a → sumList F (g a)) xs
sumList-concatMap F g [] = refl
sumList-concatMap F g (a ∷ xs) = trans (sumList-++ F (g a) _) (+-congˡ (sumList-concatMap F g xs))

sumList-map : ∀ {A B : Set} (F : B → Carrier) (g : A → B) xs → sumList F (map g xs) ≈ sumList (λ a → F (g a)) xs
sumList-map F g [] = refl
sumList-map F g (a ∷ xs) = +-congˡ (sumList-map F g xs)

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

consIf : ∀ {A B : Set} → Dec A → B → List B → List B
consIf (yes _) x xs = x ∷ xs
consIf (no _) x xs = xs

filterL : ∀ {A : Set} {P : A → Set} → (∀ x → Dec (P x)) → List A → List A
filterL P? [] = []
filterL P? (x ∷ xs) = consIf (P? x) x (filterL P? xs)

consIf-sum : ∀ {A B : Set} (q : Dec A) (F : B → Carrier) x xs →
  sumList F (consIf q x xs) ≈ select q * F x + sumList F xs
consIf-sum (yes _) F x xs = +-congʳ (sym (*-identityˡ _))
consIf-sum (no _) F x xs = trans (sym (+-identityˡ _)) (+-congʳ (sym (trans (*-congʳ refl) (zeroˡ _))))

filterL-sum : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) (F : A → Carrier) xs →
  sumList F (filterL P? xs) ≈ sumList (λ x → select (P? x) * F x) xs
filterL-sum P? F [] = refl
filterL-sum P? F (x ∷ xs) = trans (consIf-sum (P? x) F x (filterL P? xs)) (+-congˡ (filterL-sum P? F xs))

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
-- Filtering preserves membership, absence of repetitions and All

∈-filterL : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) {K xs} → K ∈ xs → P K → K ∈ filterL P? xs
∈-filterL P? {K} {x ∷ xs} (here P.refl) p = go (P? K)
  where
    go : (q : Dec _) → K ∈ consIf q K (filterL P? xs)
    go (yes _) = here P.refl
    go (no ¬p) = ⊥-elim (¬p p)
∈-filterL P? {K} {x ∷ xs} (there mem) p = go (P? x) (∈-filterL P? mem p)
  where
    go : (q : Dec _) → K ∈ filterL P? xs → K ∈ consIf q x (filterL P? xs)
    go (yes _) = there
    go (no _) = λ m → m

filterL-sound : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) (xs : List A) {K : A} → K ∈ filterL P? xs → P K
filterL-sound P? [] ()
filterL-sound {P = P} P? (x ∷ xs) {K} mem = go (P? x) mem
  where
    go : (q : Dec (P x)) → K ∈ consIf q x (filterL P? xs) → P K
    go (yes px) (here P.refl) = px
    go (yes _) (there m) = filterL-sound P? xs m
    go (no _) m = filterL-sound P? xs m

All-filterL : ∀ {A : Set} {P : A → Set} {Q : A → Set} (P? : ∀ x → Dec (P x)) {xs} → All.All Q xs → All.All Q (filterL P? xs)
All-filterL P? All.[] = All.[]
All-filterL P? {x ∷ xs} (qx All.∷ qs) = go (P? x)
  where
    go : (q : Dec _) → All.All _ (consIf q x (filterL P? xs))
    go (yes _) = qx All.∷ All-filterL P? qs
    go (no _) = All-filterL P? qs

unique-filterL : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) {xs} → Unique xs → Unique (filterL P? xs)
unique-filterL P? AP.[] = AP.[]
unique-filterL P? {x ∷ xs} (ux AP.∷ u) = go (P? x)
  where
    go : (q : Dec _) → Unique (consIf q x (filterL P? xs))
    go (yes _) = All-filterL P? ux AP.∷ unique-filterL P? u
    go (no _) = unique-filterL P? u

all-lookup : ∀ {A : Set} {Q : A → Set} {xs : List A} → All.All Q xs → ∀ i → Q (lookup xs i)
all-lookup (q All.∷ qs) zero = q
all-lookup (q All.∷ qs) (suc i) = all-lookup qs i

-- On a list without repetitions, `lookup` is injective.
lookup-injective : ∀ {A : Set} {xs : List A} → Unique xs → ∀ {i j} → lookup xs i ≡ lookup xs j → i ≡ j
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {zero} {zero} eq = P.refl
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {zero} {suc j} eq = ⊥-elim (all-lookup ux j eq)
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {suc i} {zero} eq = ⊥-elim (all-lookup ux i (P.sym eq))
lookup-injective {xs = x ∷ xs} (ux AP.∷ u) {suc i} {suc j} eq = P.cong suc (lookup-injective u eq)

------------------------------------------------------------------------
-- The identity matrix as a 0/1 selection

I-diag : ∀ {k} (i : Fin k) → I i i ≈ 1#
I-diag zero = refl
I-diag (suc i) = I-diag i

I-off : ∀ {k} {i j : Fin k} → i ≢ j → I i j ≈ 0#
I-off {i = zero} {zero} ne = contradiction P.refl ne
I-off {i = zero} {suc j} ne = refl
I-off {i = suc i} {zero} ne = refl
I-off {i = suc i} {suc j} ne = I-off (λ eq → ne (P.cong suc eq))

select-I : ∀ {k} {i j : Fin k} (q : Dec (i ≡ j)) → select q ≈ I i j
select-I {i = i} (yes P.refl) = sym (I-diag i)
select-I {k} {i} {j} (no ne) = sym (I-off {k} {i} {j} ne)

------------------------------------------------------------------------
-- The enumeration of the labels of a downset

module Enumeration {n d : ℕ} (lev : Word n d → ℕ) (H : ℕ) where
  private module D = Downset lev H

  labels : List (Word n d)
  labels = filterL D.Label? (allWords n d)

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
      ≈⟨ sym (filterL-sum D.Label? F (allWords n d)) ⟩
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
      mem = ∈-filterL {P = D.Label} D.Label? (∈-allWords K) l

  -- Every enumerated word is a label.
  e-label : ∀ i → D.Label (e i)
  e-label i = filterL-sound {P = D.Label} D.Label? (allWords n d) (∈-lookup {xs = labels} i)

  -- (c) The enumeration has no repetitions.
  e-injective : ∀ {i j} → e i ≡ e j → i ≡ j
  e-injective = lookup-injective (unique-filterL {P = D.Label} D.Label? (unique-allWords n d))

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
