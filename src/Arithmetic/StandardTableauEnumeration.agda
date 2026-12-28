{-# OPTIONS --safe --without-K #-}

-- An enumeration of the standard tableaux of a shape.
--
-- For cells `cell : Fin n → ℕ × ℕ` a tableau is the word of its n distinct entries.  Testing all n^n words
-- gives a finite family `standardAt : Fin count → Tableau` of standard tableaux with
--   * `standardAt-injective`: different indices have different words;
--   * `standardAt-complete`: every standard tableau has the word of a member.
-- Tableaux are compared by their words, because a tableau also contains a proof that its entries are distinct.
-- The enumeration is a specification, not an efficient algorithm.  `Arithmetic.StandardTableauList` treats
-- rectangles through lattice words.

module Arithmetic.StandardTableauEnumeration where

open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; filter; tabulate; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-tabulate⁺; ∈-lookup)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (index)
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
import Data.Rational.Properties as QP
open import Data.Vec.Base as Vec using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_→?_)

open import Arithmetic.ColumnReadOrder using (module Tableaux)
open import Arithmetic.LabelEnumeration QP.+-*-commutativeRing using (lookup-injective)
open import Tensor.WordBasis using (wix; wenum; wenum-wix; wix-wenum)

module _ {n : ℕ} (cell : Fin n → ℕ × ℕ) where
  open Tableaux cell

  private
    Distinct : Vec (Fin n) n → Set
    Distinct w = ∀ i j → Vec.lookup w i ≡ Vec.lookup w j → i ≡ j

    distinct? : ∀ w → Dec (Distinct w)
    distinct? w = FinP.all? (λ i → FinP.all? (λ j → (Vec.lookup w i FinP.≟ Vec.lookup w j) →? (i FinP.≟ j)))

    -- the word of a standard tableau
    StandardWord : Vec (Fin n) n → Set
    StandardWord w = ∃ λ (d : Distinct w) → Standard (tableau w d)

    standardWord? : ∀ w → Dec (StandardWord w)
    standardWord? w = decide (distinct? w)
      where
      decide : Dec (Distinct w) → Dec (StandardWord w)
      decide (no ¬d) = no (λ (d , _) → ¬d d)
      decide (yes d) = test (Standard? (tableau w d))
        where
        test : Dec (Standard (tableau w d)) → Dec (StandardWord w)
        test (yes s) = yes (d , s)
        test (no ¬s) = no (λ (_ , s) → ¬s s)

    words : List (Vec (Fin n) n)
    words = filter standardWord? (tabulate (wenum n))

    words-unique : Unique words
    words-unique = UniqueP.filter⁺ standardWord? (UniqueP.tabulate⁺
      (λ {i} {j} e → trans (sym (wix-wenum n i)) (trans (cong wix e) (wix-wenum n j))))

    words-standard : All StandardWord words
    words-standard = AllP.all-filter standardWord? (tabulate (wenum n))

    words-complete : ∀ w → StandardWord w → w ∈ words
    words-complete w s = ∈-filter⁺ standardWord?
      (subst (_∈ tabulate (wenum n)) (wenum-wix w) (∈-tabulate⁺ (wix w))) s

    standard-word : ∀ i → StandardWord (lookup words i)
    standard-word i = All.lookup words-standard (∈-lookup i)

  -- opaque, so that type checking never evaluates the list
  abstract
    -- the number of standard tableaux
    count : ℕ
    count = length words

    standardAt : Fin count → Tableau
    standardAt i = tableau (lookup words i) (proj₁ (standard-word i))

    standardAt-standard : ∀ i → Standard (standardAt i)
    standardAt-standard i = proj₂ (standard-word i)

    standardAt-injective : ∀ i j → word (standardAt i) ≡ word (standardAt j) → i ≡ j
    standardAt-injective i j = lookup-injective words-unique

    standardAt-complete : ∀ t → Standard t → ∃ λ i → word (standardAt i) ≡ word t
    standardAt-complete t s = index member , sym (lookup-index member)
      where
      member : word t ∈ words
      member = words-complete (word t) (distinct t , s)
