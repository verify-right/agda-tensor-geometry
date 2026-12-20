{-# OPTIONS --safe --without-K #-}
-- Submodularity from the copying inequality: Eto, The Integers We Thought We
-- Knew, Corollary A.4(a), derived from Lemma A.3.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Lemma A.3 states δ(J ∪ {z}) + δ(I) ≤ δ(J) + δ(I ∪ {z}) for finite
-- I ⊆ J with I ≠ ∅ and z ∉ J. Its proof ends with a limit q → ∞ and is not
-- formalized here; it is the hypothesis `Copying`. Corollary A.4(a) follows
-- by telescoping: list B \ A as z₁, …, z_k, put Jᵢ = A ∪ {z₁,…,zᵢ} and
-- Iᵢ = (A ∩ B) ∪ {z₁,…,zᵢ}, and add the k instances
--   δ(Jᵢ₊₁) + δ(Iᵢ) ≤ δ(Jᵢ) + δ(Iᵢ₊₁).
-- Cancelling the middle terms needs only a preordered commutative monoid with
-- cancellation; no modularity of δ is assumed.
--
-- Finite sets are lists and adding a point is `_∷_`. The new points form a
-- duplicate-free list zs disjoint from A, so every step meets the hypothesis
-- z ∉ J. δ need not be invariant under permutation: the conclusion is stated
-- for the lists zs ++ A (= A ∪ B) and zs ++ C (= B, where C = A ∩ B).

open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym; trans)

module Arithmetic.CopySubmodular
  {a ℓ : Level} {G : Set a}
  (_+_ : G → G → G) (_≤_ : G → G → Set ℓ)
  (≤-refl : ∀ {x} → x ≤ x)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (+-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v))
  (+-comm : ∀ x y → (x + y) ≡ (y + x))
  (interchange : ∀ x y u v → ((x + y) + (u + v)) ≡ ((x + v) + (u + y)))
  (cancelʳ : ∀ {x y k} → (x + k) ≤ (y + k) → x ≤ y)
  where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.All.Properties using (All¬⇒¬Any)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Binary.Subset.Propositional.Properties using (++⁺ʳ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Negation using (¬_)

-- Hypothesis of Lemma A.3 for a set function δ on lists of sites; c ∈ I
-- witnesses I ≠ ∅.
Copying : {S : Set a} → (List S → G) → Set _
Copying {S} δ = ∀ {I J : List S} {z c : S} → I ⊆ J → c ∈ I → z ∉ J →
  (δ (z ∷ J) + δ I) ≤ (δ J + δ (z ∷ I))

private
  -- From a + b ≤ c + d and c + e ≤ f + b, cancel b and c.
  telescope : ∀ {a b c d e f} → (a + b) ≤ (c + d) → (c + e) ≤ (f + b) →
              (a + e) ≤ (f + d)
  telescope {a} {b} {c} {d} {e} {f} p q = cancelʳ {k = c + b}
    (subst (_≤ ((f + d) + (c + b))) (interchange a b c e)
      (subst (((a + b) + (c + e)) ≤_)
             (trans (+-comm (c + d) (f + b)) (sym (interchange f d c b)))
             (+-mono p q)))

  fresh : ∀ {S : Set a} {z : S} {zs A : List S} →
          All (λ y → ¬ z ≡ y) zs → z ∉ A → z ∉ zs ++ A
  fresh {zs = zs} d n m with ∈-++⁻ zs m
  ... | inj₁ m′ = All¬⇒¬Any d m′
  ... | inj₂ m′ = n m′

-- Eto, Corollary A.4(a): for C ⊆ A with C ≠ ∅ and duplicate-free new sites
-- zs outside A, δ(zs ++ A) + δ(C) ≤ δ(A) + δ(zs ++ C).
copy-submodular : ∀ {S : Set a} (δ : List S → G) → Copying δ →
  ∀ {A C : List S} {c : S} (zs : List S) →
  C ⊆ A → c ∈ C → Unique zs → All (_∉ A) zs →
  (δ (zs ++ A) + δ C) ≤ (δ A + δ (zs ++ C))
copy-submodular δ copy [] _ _ _ _ = ≤-refl
copy-submodular δ copy {A} {C} (z ∷ zs) C⊆A c∈C (z∉zs ∷ u) (z∉A ∷ out) =
  telescope
    (copy (++⁺ʳ zs C⊆A) (∈-++⁺ʳ zs c∈C) (fresh z∉zs z∉A))
    (copy-submodular δ copy zs C⊆A c∈C u out)
