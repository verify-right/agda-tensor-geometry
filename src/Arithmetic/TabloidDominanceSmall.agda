{-# OPTIONS --safe --without-K #-}

-- James Lemma 8.3 (tabloid triangularity) for the shapes (2,1), (2,2), (3,1), (3,2),
-- (2,2,1), by exhaustive decision.
--
-- A filling of a shape with cell tables `rowC`, `colC` (cell ↦ row, cell ↦ column) is a
-- vector `pv` giving the cell of each entry; the entry-to-row and entry-to-column maps
-- are `rowC ∘ pv` and `colC ∘ pv`.  `Check.shape-ok` states `KeyLemma` for every
-- injective filling.  All functions `Fin n → Fin n` are enumerated by `vecs`, which
-- contains every vector (`complete`); `∀fun?` decides a pointwise-invariant property of
-- functions.  Python cross-check: examples/python/tabloid_dominance_check.py.
-- Reference: James, LNM 682, §8.

module Arithmetic.TabloidDominanceSmall where

open import Arithmetic.TabloidDominance

open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (all?; any?; _≟_; _<?_)
open import Data.List.Base using (List; []; _∷_; map; concatMap; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin; ∈-map⁺; ∈-concatMap⁺)
open import Data.List.Relation.Unary.Any as Any using (here)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using ()
open import Data.Nat.Base using (ℕ; suc; zero)
open import Data.Fin.Base using ()
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (toWitness; _→?_; ¬?)
open import Data.Unit.Base using (tt)

-- All vectors, and completeness of the list.
vecs : ∀ (m n : ℕ) → List (Vec (Fin m) n)
vecs m zero = [] ∷ []
vecs m (suc n) = concatMap (λ a → map (a ∷_) (vecs m n)) (allFin m)

complete : ∀ {m n} (v : Vec (Fin m) n) → v ∈ vecs m n
complete [] = here refl
complete {m} {suc n} (a ∷ v) =
  ∈-concatMap⁺ (λ a' → map (a' ∷_) (vecs m n))
    (Any.map (λ { {x} refl → ∈-map⁺ (x ∷_) (complete v) }) (∈-allFin a))

∀vec? : ∀ {m n} {P : Vec (Fin m) n → Set} → (∀ v → Dec (P v)) → Dec (∀ v → P v)
∀vec? {m} {n} P? with All.all? P? (vecs m n)
... | yes a = yes (λ v → All.lookup a (complete v))
... | no ¬a = no (λ h → ¬a (All.universal h (vecs m n)))

-- Decide a property of functions that respects pointwise equality.
∀fun? : ∀ {m n} {P : (Fin n → Fin m) → Set} →
        (∀ f g → (∀ x → f x ≡ g x) → P f → P g) →
        (∀ v → Dec (P (lookup v))) → Dec (∀ f → P f)
∀fun? {P = P} resp P? with ∀vec? P?
... | yes h = yes (λ f → resp (lookup (tabulate f)) f (lookup∘tabulate f) (h (tabulate f)))
... | no ¬h = no (λ H → ¬h (λ v → H (lookup v)))

injective? : ∀ {n} (f : Fin n → Fin n) → Dec (Injective f)
injective? f = all? (λ x → all? (λ y → (f x ≟ f y) →? (x ≟ y)))

module _ {ℓ n : ℕ} (row : Tabloid ℓ n) (col : Fin n → ℕ) where

  -- the conclusion of KeyLemma for one σ
  KeyAt : (Fin n → Fin n) → Set
  KeyAt σ = Injective σ → ColumnPreserving row col σ → (∃ λ x → σ x ≢ x) →
            (λ x → row (σ x)) ◁ row

  keyAt-resp : ∀ f g → (∀ x → f x ≡ g x) → KeyAt f → KeyAt g
  keyAt-resp f g e k inj cp (x , gx≢x) =
    ◁-cong (λ y → cong row (e y)) (λ _ → refl)
      (k (λ a b h → inj a b (trans (sym (e a)) (trans h (e b))))
         (λ y → trans (cong col (e y)) (cp y))
         (x , λ fx≡x → gx≢x (trans (sym (e x)) fx≡x)))

  columnPreserving? : ∀ f → Dec (ColumnPreserving row col f)
  columnPreserving? f = all? (λ x → col (f x) ℕ.≟ col x)

  columnStandard? : Dec (ColumnStandard row col)
  columnStandard? = all? (λ x → all? (λ y →
    (col x ℕ.≟ col y) →? ((x <? y) →? (row x <? row y))))

  moves? : ∀ (f : Fin n → Fin n) → Dec (∃ λ x → f x ≢ x)
  moves? f = any? (λ x → ¬? (f x ≟ x))

  keyAt? : ∀ f → Dec (KeyAt f)
  keyAt? f = injective? f →? (columnPreserving? f →? (moves? f →? ((λ x → row (f x)) ◁? row)))

  keyLemma? : Dec (KeyLemma row col)
  keyLemma? = columnStandard? →? ∀fun? keyAt-resp (λ v → keyAt? (lookup v))

-- All injective fillings of the shape with cell tables rowC, colC.
module Check {ℓ n : ℕ} (rowC : Vec (Fin ℓ) n) (colC : Vec ℕ n) where

  Shape : Set
  Shape = ∀ (pv : Vec (Fin n) n) → Injective (lookup pv) →
          KeyLemma (λ x → lookup rowC (lookup pv x)) (λ x → lookup colC (lookup pv x))

  decide : Dec Shape
  decide = ∀vec? (λ pv → injective? (lookup pv) →?
             keyLemma? (λ x → lookup rowC (lookup pv x)) (λ x → lookup colC (lookup pv x)))

private
  a0 a1 : ∀ {k} → Fin (suc (suc k))
  a0 = zero
  a1 = suc zero
  a2 : ∀ {k} → Fin (suc (suc (suc k)))
  a2 = suc (suc zero)

-- Each shape: cell tables (row, column), then the checked statement.
rows21 : Vec (Fin 2) 3
rows21 = a0 ∷ a0 ∷ a1 ∷ []
cols21 : Vec ℕ 3
cols21 = 0 ∷ 1 ∷ 0 ∷ []

shape-21 : Check.Shape rows21 cols21
shape-21 = toWitness {a? = Check.decide rows21 cols21} tt

rows22 : Vec (Fin 2) 4
rows22 = a0 ∷ a0 ∷ a1 ∷ a1 ∷ []
cols22 : Vec ℕ 4
cols22 = 0 ∷ 1 ∷ 0 ∷ 1 ∷ []

shape-22 : Check.Shape rows22 cols22
shape-22 = toWitness {a? = Check.decide rows22 cols22} tt

rows31 : Vec (Fin 2) 4
rows31 = a0 ∷ a0 ∷ a0 ∷ a1 ∷ []
cols31 : Vec ℕ 4
cols31 = 0 ∷ 1 ∷ 2 ∷ 0 ∷ []

shape-31 : Check.Shape rows31 cols31
shape-31 = toWitness {a? = Check.decide rows31 cols31} tt
