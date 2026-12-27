{-# OPTIONS --safe --without-K #-}

-- Dominance order on tabloids (James, LNM 682, §3 and §8).
--
-- A tabloid with ℓ rows on the entries 0, …, n-1 is the function `Fin n → Fin ℓ` sending
-- an entry to its row (row 0 on top).  For a row index r and an entry i,
--
--   count t r i = #{ x ≤ i : t x ≤ r },
--
-- the number of entries ≤ i lying in the first r+1 rows.  The tabloid s is dominated
-- by t, `s ⊴ t`, when count s r i ≤ count t r i for all r and i: small entries sit
-- higher in t.  `s ◁ t` is the strict version, `s ⊴ t` and not `t ⊴ s`.
--
-- Results: `⊴-refl`, `⊴-trans`, `◁-trans`, `◁-irrefl`, `◁-⊴-trans`, `⊴-◁-trans`.
-- The strict order is what `Arithmetic.TriangularIndependence` asks of the index set.
--
-- `ColumnStandard`, `ColumnPreserving` and `KeyLemma` state the content of
-- James Lemma 8.3: for a column-standard tableau (rows increase down each column)
-- with entry-to-row map `row` and entry-to-column map `col`, a column-preserving
-- permutation σ ≠ id gives a tabloid `row ∘ σ` strictly below `row`.  Here σ = c⁻¹
-- for c in the column group, and `row ∘ σ` is the tabloid {c t} (see
-- `Arithmetic.GarnirTableau.rowIn`).  `KeyLemma` is proved in
-- `Arithmetic.TabloidDominanceGeneral` (`key-lemma-general`); `Arithmetic.TabloidDominanceSmall`
-- checks small shapes by exhaustive decision.

module Arithmetic.TabloidDominance where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≤?_; all?)
open import Data.Nat.Properties using () renaming (_≤?_ to _≤ℕ?_)
open import Data.List.Base using (tabulate)
open import Data.List.Properties using (tabulate-cong)
open import Data.Nat.Base using (ℕ; _≤_; _<_; _*_)
open import Data.Nat.ListAction using (sum)
open import Data.Nat.Properties using (≤-refl; ≤-trans)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; sym; subst₂)
open import Relation.Nullary using (¬_; Dec; does)
open import Relation.Nullary.Decidable using (map′; _×?_; ¬?)

Tabloid : ℕ → ℕ → Set
Tabloid ℓ n = Fin n → Fin ℓ

private
  flag : ∀ {P : Set} → Dec P → ℕ
  flag d = if does d then 1 else 0

Injective : ∀ {n} → (Fin n → Fin n) → Set
Injective σ = ∀ x y → σ x ≡ σ y → x ≡ y

module _ {ℓ n : ℕ} where

  -- #{ x ≤ i : t x ≤ r }
  count : Tabloid ℓ n → Fin ℓ → Fin n → ℕ
  count t r i = sum (tabulate (λ x → flag (x ≤? i) * flag (t x ≤? r)))

  -- a record, so that s and t are inferred from a proof of s ⊴ t
  record _⊴_ (s t : Tabloid ℓ n) : Set where
    constructor dominated
    field count≤ : ∀ r i → count s r i ≤ count t r i

  open _⊴_ public

  count-cong : ∀ {s t : Tabloid ℓ n} → (∀ x → s x ≡ t x) → ∀ r i → count s r i ≡ count t r i
  count-cong e r i = cong sum (tabulate-cong (λ x → cong (λ z → flag (x ≤? i) * flag (z ≤? r)) (e x)))

  _⊴?_ : (s t : Tabloid ℓ n) → Dec (s ⊴ t)
  s ⊴? t = map′ dominated count≤
    (all? (λ r → all? (λ i → count s r i ≤ℕ? count t r i)))

  _◁_ : Tabloid ℓ n → Tabloid ℓ n → Set
  s ◁ t = s ⊴ t × ¬ (t ⊴ s)

  _◁?_ : (s t : Tabloid ℓ n) → Dec (s ◁ t)
  s ◁? t = (s ⊴? t) ×? ¬? (t ⊴? s)

  ⊴-refl : ∀ {t} → t ⊴ t
  ⊴-refl = dominated (λ r i → ≤-refl)

  ⊴-trans : ∀ {s t u} → s ⊴ t → t ⊴ u → s ⊴ u
  ⊴-trans st tu = dominated (λ r i → ≤-trans (count≤ st r i) (count≤ tu r i))

  ◁-⊴ : ∀ {s t} → s ◁ t → s ⊴ t
  ◁-⊴ = proj₁

  ◁-⊴-trans : ∀ {s t u} → s ◁ t → t ⊴ u → s ◁ u
  ◁-⊴-trans (st , nts) tu = ⊴-trans st tu , λ us → nts (⊴-trans tu us)

  ⊴-◁-trans : ∀ {s t u} → s ⊴ t → t ◁ u → s ◁ u
  ⊴-◁-trans st (tu , ntu) = ⊴-trans st tu , λ us → ntu (⊴-trans us st)

  ◁-trans : ∀ {s t u} → s ◁ t → t ◁ u → s ◁ u
  ◁-trans st tu = ◁-⊴-trans st (◁-⊴ tu)

  ◁-irrefl : ∀ {t} → ¬ (t ◁ t)
  ◁-irrefl (_ , n) = n ⊴-refl

  ◁-cong : ∀ {s t s' t' : Tabloid ℓ n} → (∀ x → s x ≡ s' x) → (∀ x → t x ≡ t' x) → s ◁ t → s' ◁ t'
  ◁-cong es et (st , nts) =
    dominated (λ r i → subst₂ _≤_ (count-cong es r i) (count-cong et r i) (count≤ st r i))
    , λ ts' → nts (dominated (λ r i → subst₂ _≤_ (sym (count-cong et r i)) (sym (count-cong es r i)) (count≤ ts' r i)))

  -- James Lemma 8.3, in terms of entry-to-row and entry-to-column maps.
  module _ (row : Tabloid ℓ n) (col : Fin n → ℕ) where

    ColumnStandard : Set
    ColumnStandard = ∀ x y → col x ≡ col y → x Fin.< y → row x Fin.< row y

    ColumnPreserving : (Fin n → Fin n) → Set
    ColumnPreserving σ = ∀ x → col (σ x) ≡ col x

    KeyLemma : Set
    KeyLemma = ColumnStandard → ∀ σ → Injective σ → ColumnPreserving σ →
               (∃ λ x → σ x ≢ x) → (λ x → row (σ x)) ◁ row
