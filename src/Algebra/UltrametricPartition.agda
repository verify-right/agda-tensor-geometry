{-# OPTIONS --safe --without-K #-}
-- Ultrametrics give nested partitions (one direction of the partition/ultrametric correspondence).
-- d : A → A → ℕ with d x x = 0, symmetry and the strong triangle inequality d x z ≤ d x y ⊔ d y z.
-- For each threshold t > 0, x ~ₜ y ⇔ d x y < t is an equivalence relation (`equivalence`), and the
-- partitions are nested: s ≤ t and x ~ₛ y imply x ~ₜ y (`nested`).
-- Merge times are natural numbers here; the roadmap's rational times with −∞ are not formalized.
-- Reference: standard (dendrograms as ultrametrics); exact source citation still to be added.
module Algebra.UltrametricPartition where

open import Data.Nat.Base using (ℕ; _<_; _≤_; _⊔_; suc; zero; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; <-≤-trans; ⊔-lub; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Binary.Structures using (IsEquivalence)

record Ultrametric {a} (A : Set a) : Set a where
  field
    d : A → A → ℕ
    d-self : ∀ x → d x x ≡ 0
    d-sym : ∀ x y → d x y ≡ d y x
    strong : ∀ x y z → d x z ≤ d x y ⊔ d y z

module _ {a} {A : Set a} (U : Ultrametric A) where
  open Ultrametric U

  _~[_]_ : A → ℕ → A → Set
  x ~[ t ] y = d x y < t

  equivalence : ∀ t → 0 < t → IsEquivalence (λ x y → x ~[ t ] y)
  equivalence t t>0 = record
    { refl = λ {x} → subst (_< t) (sym (d-self x)) t>0
    ; sym = λ {x} {y} h → subst (_< t) (d-sym x y) h
    ; trans = λ {x} {y} {z} h k → <-≤-trans′ (strong x y z) (⊔-lub h k) }
    where
    <-≤-trans′ : ∀ {m n} → m ≤ n → suc n ≤ t → m < t
    <-≤-trans′ m≤n n<t = ≤-trans (s≤s m≤n) n<t

  nested : ∀ {s t x y} → s ≤ t → x ~[ s ] y → x ~[ t ] y
  nested s≤t h = ≤-trans h s≤t
