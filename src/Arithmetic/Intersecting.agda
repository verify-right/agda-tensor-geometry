{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Finite sites are numbered by Fin n. A mask records a subset without
-- requiring decidable equality of the underlying geometric points.
open import Data.Nat.Base using (ℕ)
module Arithmetic.Intersecting {n : ℕ} where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties
open import Data.Fin.Subset.Induction using (Acc; acc; ⊂-wellFounded)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; cong; sym; trans)

private
  SiteSet = Subset n

  merge : ∀ {A B C : SiteSet} → A ⊆ C → B ⊆ C → A ∪ B ⊆ C
  merge {A} {B} f g p with x∈p∪q⁻ A B p
  ... | inj₁ a = f a
  ... | inj₂ b = g b

  remove : SiteSet → Fin n → SiteSet
  remove B z = B ∩ ∁ ⁅ z ⁆

  fresh : ∀ B z → z ∉ remove B z
  fresh B z e = x∈∁p⇒x∉p (p∩q⊆q B (∁ ⁅ z ⁆) e) (x∈⁅x⁆ z)

  restore : ∀ B z → z ∈ B → remove B z ∪ ⁅ z ⁆ ≡ B
  restore B z mem = ⊆-antisym
    (merge (p∩q⊆p B (∁ ⁅ z ⁆))
      (λ e → subst (_∈ B) (sym (x∈⁅y⁆⇒x≡y z e)) mem)) back
    where
    back : B ⊆ remove B z ∪ ⁅ z ⁆
    back {x} p with x ∈? ⁅ z ⁆
    ... | yes e = x∈p∪q⁺ (inj₂ e)
    ... | no ne = x∈p∪q⁺ (inj₁ (x∈p∩q⁺ (p , x∉p⇒x∈∁p ne)))

-- Induct from A ∩ B to B, keeping A fixed. The step only adds sites
-- outside A, so the very same shared point works at every stage.
extend : ∀ {p} (A : SiteSet) (P : SiteSet → Set p) →
  (∀ B → B ⊆ A → Nonempty B → P B) →
  (∀ B z → Nonempty B → z ∉ A ∪ B → P B → P (B ∪ ⁅ z ⁆)) →
  ∀ B → Nonempty (A ∩ B) → P B
extend A P base step = λ B → go B (⊂-wellFounded B)
  where
  go : ∀ B → Acc _⊂_ B → Nonempty (A ∩ B) → P B
  go B (acc rec) (w , hit) with nonempty? (B ∩ ∁ A)
  ... | no empty = base B sub (w , p∩q⊆q A B hit)
    where
    sub : B ⊆ A
    sub {x} b with x ∈? A
    ... | yes a = a
    ... | no na = ⊥-elim (empty (x , x∈p∩q⁺ (b , x∉p⇒x∈∁p na)))
  ... | yes (z , e) = subst P (restore B z mem)
      (step R z (w , wr) outside-both (go R (rec smaller) (w , x∈p∩q⁺ (wa , wr))))
    where
    R = remove B z
    mem = p∩q⊆p B (∁ A) e
    absent : z ∉ A
    absent = x∈∁p⇒x∉p (p∩q⊆q B (∁ A) e)
    wa = p∩q⊆p A B hit
    wr : w ∈ R
    wr = x∈p∩q⁺ (p∩q⊆q A B hit , x∉p⇒x∈∁p
      (λ eq → absent (subst (_∈ A) (x∈⁅y⁆⇒x≡y z eq) wa)))
    smaller : R ⊂ B
    smaller = p∩q⊆p B (∁ ⁅ z ⁆) , z , mem , fresh B z
    outside-both : z ∉ A ∪ R
    outside-both h with x∈p∪q⁻ A R h
    ... | inj₁ a = absent a
    ... | inj₂ r = fresh B z r

private
  unchanged : ∀ (A B : SiteSet) z → z ∉ A ∪ B → A ∩ (B ∪ ⁅ z ⁆) ≡ A ∩ B
  unchanged A B z out = ⊆-antisym drop
    (λ h → x∈p∩q⁺ (p∩q⊆p A B h , p⊆p∪q ⁅ z ⁆ (p∩q⊆q A B h)))
    where
    drop : A ∩ (B ∪ ⁅ z ⁆) ⊆ A ∩ B
    drop h with x∈p∩q⁻ A (B ∪ ⁅ z ⁆) h
    ... | a , u with x∈p∪q⁻ B ⁅ z ⁆ u
    ...   | inj₁ b = x∈p∩q⁺ (a , b)
    ...   | inj₂ e = ⊥-elim (out (p⊆p∪q B (subst (_∈ A) (x∈⁅y⁆⇒x≡y z e) a)))
