{-# OPTIONS --safe --without-K #-}
-- Counting half of a cut against the size of the original set.
--
-- Eto, The Integers We Thought We Knew, Theorem A.9 ("Two facts on
-- finite planar sets" / the induction proof of Lemma A.9):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- In the inductive step of Lemma A.9, Z is cut along a line ℓ through
-- two points a ≠ b of Z. Writing K = Z ∩ ℓ for the collinear points of
-- Z lying exactly on the cut, and e₁ ≠ e₂ for the two extreme points of
-- K (so {e₁,e₂} ⊆ K, |K| ≥ 2 since a,b ∈ K), the replacement sets are
--   Y± = (Z ∩ int H±) ∪ {e₁, e₂}.
-- The proof needs only one counting fact: "since each open side
-- contains a point of Z and ℓ contains at least two, |Y±| ≤ |Z| - 1."
--
-- This module isolates exactly that counting fact as arithmetic on
-- `Data.Fin.Subset` cardinalities, independent of plane geometry: Sign,
-- H⁺, H⁻, Z₀ are reused from `Arithmetic.CutMasks`, and "ℓ contains at
-- least two [points of Z]" becomes a lower bound on the size of the
-- original zero part Z ∩ Z₀ ss (the points of Z on the cutting line,
-- before any new intersections are added). The two selected extremes
-- are an arbitrary 2-element subset E of the universe disjoint from the
-- open side being replaced; the bound holds whether or not E's points
-- come from Z, which is the scope note "count original sites separately
-- from new intersections": the budget |Z| - 1 is spent against Z's own
-- partition into two open sides and the original zero part, and does
-- not depend on which sites E happens to add (row G1, `CutMasks`).
module Arithmetic.CutCounts where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-suc; +-assoc; +-comm; +-mono-≤; ≤-trans; ≤-reflexive; ≤-refl)
open import Data.Bool.Base using (_∧_; _∨_)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Data.Vec.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
open import Data.Fin.Subset using (Subset; Side; inside; outside; _∪_; _∩_; ⊥; ∣_∣)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; trans; sym)

open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖; Z₀; side₀)

------------------------------------------------------------------------
-- A universal cardinality fact: disjoint sets add.

-- Adjoining two disjoint masks, the size of the union is the sum of
-- the sizes. (Not supplied by `Data.Fin.Subset.Properties`, which only
-- gives the one-sided bounds `∣p∣≤∣p∪q∣` etc.)
∣∪∣-of-disjoint : {n : ℕ} (p q : Subset n) → p ∩ q ≡ ⊥ → ∣ p ∪ q ∣ ≡ ∣ p ∣ + ∣ q ∣
∣∪∣-of-disjoint []            []           h = refl
∣∪∣-of-disjoint (outside ∷ p) (outside ∷ q) h = ∣∪∣-of-disjoint p q (∷-injectiveʳ h)
∣∪∣-of-disjoint (outside ∷ p) (inside  ∷ q) h =
  trans (cong suc (∣∪∣-of-disjoint p q (∷-injectiveʳ h))) (sym (+-suc (∣ p ∣) (∣ q ∣)))
∣∪∣-of-disjoint (inside  ∷ p) (outside ∷ q) h = cong suc (∣∪∣-of-disjoint p q (∷-injectiveʳ h))
∣∪∣-of-disjoint (inside  ∷ p) (inside  ∷ q) h with ∷-injectiveˡ h
... | ()

------------------------------------------------------------------------
-- Strict sides: sites with sign ⊕ only, or ⊖ only (excluding the zero
-- sites that `CutMasks.H⁺`/`H⁻` still carry).

sideOpen⁺ sideOpen⁻ : Sign → Side
sideOpen⁺ ⊕  = inside
sideOpen⁺ 0s = outside
sideOpen⁺ ⊖  = outside

sideOpen⁻ ⊕  = outside
sideOpen⁻ 0s = outside
sideOpen⁻ ⊖  = inside

open⁺ open⁻ : {n : ℕ} → Vec Sign n → Subset n
open⁺ = map sideOpen⁺
open⁻ = map sideOpen⁻

module _ {n : ℕ} (ss : Vec Sign n) (Z : Subset n) where

  -- The two open sides of Z (strict sign, no zero sites) and the
  -- original zero part of Z (the points of Z on the cutting line,
  -- before any mask of new intersections is added).
  open⁺OfZ open⁻OfZ zeroOfZ : Subset n
  open⁺OfZ = Z ∩ open⁺ ss
  open⁻OfZ = Z ∩ open⁻ ss
  zeroOfZ  = Z ∩ Z₀ ss

  -- Every site of Z carries exactly one sign, so the two open sides and
  -- the zero part partition Z.
  private
    partition-pt : ∀ z s → ((z ∧ sideOpen⁺ s) ∨
                            (z ∧ sideOpen⁻ s)) ∨
                           (z ∧ side₀ s) ≡ z
    partition-pt outside _  = refl
    partition-pt inside  ⊕  = refl
    partition-pt inside  0s = refl
    partition-pt inside  ⊖  = refl

  partition : (open⁺OfZ ∪ open⁻OfZ) ∪ zeroOfZ ≡ Z
  partition = lemma ss Z
    where
    lemma : ∀ {m} (ss′ : Vec Sign m) (Z′ : Subset m) →
            ((Z′ ∩ open⁺ ss′) ∪ (Z′ ∩ open⁻ ss′)) ∪ (Z′ ∩ Z₀ ss′) ≡ Z′
    lemma []        []       = refl
    lemma (s ∷ ss′) (z ∷ Z′) = cong₂ _∷_ (partition-pt z s) (lemma ss′ Z′)

  -- The two open sides are disjoint from each other and from the
  -- original zero part.
  private
    disjoint-open-pt : ∀ z s →
      (z ∧ sideOpen⁺ s) ∧ (z ∧ sideOpen⁻ s) ≡ outside
    disjoint-open-pt outside _  = refl
    disjoint-open-pt inside  ⊕  = refl
    disjoint-open-pt inside  0s = refl
    disjoint-open-pt inside  ⊖  = refl

    disjoint-open-zero-pt : ∀ z s →
      ((z ∧ sideOpen⁺ s) ∨ (z ∧ sideOpen⁻ s))
        ∧ (z ∧ side₀ s) ≡ outside
    disjoint-open-zero-pt outside _  = refl
    disjoint-open-zero-pt inside  ⊕  = refl
    disjoint-open-zero-pt inside  0s = refl
    disjoint-open-zero-pt inside  ⊖  = refl

  disjoint-open⁺-open⁻ : open⁺OfZ ∩ open⁻OfZ ≡ ⊥
  disjoint-open⁺-open⁻ = lemma ss Z
    where
    lemma : ∀ {m} (ss′ : Vec Sign m) (Z′ : Subset m) →
            (Z′ ∩ open⁺ ss′) ∩ (Z′ ∩ open⁻ ss′) ≡ ⊥
    lemma []        []       = refl
    lemma (s ∷ ss′) (z ∷ Z′) = cong₂ _∷_ (disjoint-open-pt z s) (lemma ss′ Z′)

  disjoint-opens-zero : (open⁺OfZ ∪ open⁻OfZ) ∩ zeroOfZ ≡ ⊥
  disjoint-opens-zero = lemma ss Z
    where
    lemma : ∀ {m} (ss′ : Vec Sign m) (Z′ : Subset m) →
            ((Z′ ∩ open⁺ ss′) ∪ (Z′ ∩ open⁻ ss′)) ∩ (Z′ ∩ Z₀ ss′) ≡ ⊥
    lemma []        []       = refl
    lemma (s ∷ ss′) (z ∷ Z′) = cong₂ _∷_ (disjoint-open-zero-pt z s) (lemma ss′ Z′)

  -- Z splits, by cardinality, into its two open sides plus its original
  -- zero part.
  size-Z : ∣ Z ∣ ≡ (∣ open⁺OfZ ∣ + ∣ open⁻OfZ ∣) + ∣ zeroOfZ ∣
  size-Z = trans (cong ∣_∣ (sym partition))
                 (trans (∣∪∣-of-disjoint (open⁺OfZ ∪ open⁻OfZ) zeroOfZ disjoint-opens-zero)
                        (cong (_+ ∣ zeroOfZ ∣) (∣∪∣-of-disjoint open⁺OfZ open⁻OfZ disjoint-open⁺-open⁻)))

  ------------------------------------------------------------------------
  -- The counting bound (Eto, proof of Lemma A.9): one open side,
  -- widened by two extremes disjoint from it, has strictly fewer sites
  -- than Z, provided the original zero part has at least two sites and
  -- the other open side has at least one.

  open-bound⁺ : (E : Subset n) → ∣ E ∣ ≡ 2 → open⁺OfZ ∩ E ≡ ⊥ →
                2 ≤ ∣ zeroOfZ ∣ → 1 ≤ ∣ open⁻OfZ ∣ →
                suc ∣ open⁺OfZ ∪ E ∣ ≤ ∣ Z ∣
  open-bound⁺ E ∣E∣≡2 disjoint 2≤zero 1≤open⁻ =
    ≤-trans (≤-reflexive (cong suc ∣union∣≡))
            (≤-trans budget (≤-reflexive (sym size-Z)))
    where
    ∣union∣≡ : ∣ open⁺OfZ ∪ E ∣ ≡ ∣ open⁺OfZ ∣ + 2
    ∣union∣≡ = trans (∣∪∣-of-disjoint open⁺OfZ E disjoint) (cong (∣ open⁺OfZ ∣ +_) ∣E∣≡2)

    budget : suc (∣ open⁺OfZ ∣ + 2) ≤ (∣ open⁺OfZ ∣ + ∣ open⁻OfZ ∣) + ∣ zeroOfZ ∣
    budget = ≤-trans (≤-reflexive (sym (+-suc (∣ open⁺OfZ ∣) 2)))
                      (≤-trans (+-mono-≤ {∣ open⁺OfZ ∣} {∣ open⁺OfZ ∣} ≤-refl
                                         (+-mono-≤ 1≤open⁻ 2≤zero))
                                (≤-reflexive (sym (+-assoc (∣ open⁺OfZ ∣) (∣ open⁻OfZ ∣) (∣ zeroOfZ ∣)))))

  open-bound⁻ : (E : Subset n) → ∣ E ∣ ≡ 2 → open⁻OfZ ∩ E ≡ ⊥ →
                2 ≤ ∣ zeroOfZ ∣ → 1 ≤ ∣ open⁺OfZ ∣ →
                suc ∣ open⁻OfZ ∪ E ∣ ≤ ∣ Z ∣
  open-bound⁻ E ∣E∣≡2 disjoint 2≤zero 1≤open⁺ =
    ≤-trans (≤-reflexive (cong suc ∣union∣≡))
            (≤-trans budget (≤-reflexive (sym size-Z′)))
    where
    ∣union∣≡ : ∣ open⁻OfZ ∪ E ∣ ≡ ∣ open⁻OfZ ∣ + 2
    ∣union∣≡ = trans (∣∪∣-of-disjoint open⁻OfZ E disjoint) (cong (∣ open⁻OfZ ∣ +_) ∣E∣≡2)

    size-Z′ : ∣ Z ∣ ≡ (∣ open⁻OfZ ∣ + ∣ open⁺OfZ ∣) + ∣ zeroOfZ ∣
    size-Z′ = trans size-Z
                     (cong (_+ ∣ zeroOfZ ∣) (+-comm (∣ open⁺OfZ ∣) (∣ open⁻OfZ ∣)))

    budget : suc (∣ open⁻OfZ ∣ + 2) ≤ (∣ open⁻OfZ ∣ + ∣ open⁺OfZ ∣) + ∣ zeroOfZ ∣
    budget = ≤-trans (≤-reflexive (sym (+-suc (∣ open⁻OfZ ∣) 2)))
                      (≤-trans (+-mono-≤ {∣ open⁻OfZ ∣} {∣ open⁻OfZ ∣} ≤-refl
                                         (+-mono-≤ 1≤open⁺ 2≤zero))
                                (≤-reflexive (sym (+-assoc (∣ open⁻OfZ ∣) (∣ open⁺OfZ ∣) (∣ zeroOfZ ∣)))))
