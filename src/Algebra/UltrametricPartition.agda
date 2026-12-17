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

-- Operations: relabelling along any map, scaling by k, and products with the maximum.
open import Data.Nat.Base using (_*_)
open import Data.Nat.Properties using (*-monoʳ-≤; *-distribˡ-⊔; *-zeroʳ; ⊔-mono-≤; ⊔-assoc; ⊔-comm; m≤m⊔n; m≤n⊔m)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong₂; trans; cong)

relabel : ∀ {a b} {A : Set a} {B : Set b} → (B → A) → Ultrametric A → Ultrametric B
relabel g U = record { d = λ x y → d (g x) (g y) ; d-self = λ x → d-self (g x)
  ; d-sym = λ x y → d-sym (g x) (g y) ; strong = λ x y z → strong (g x) (g y) (g z) }
  where open Ultrametric U

scale : ∀ {a} {A : Set a} → ℕ → Ultrametric A → Ultrametric A
scale k U = record { d = λ x y → k * d x y ; d-self = λ x → trans (cong (k *_) (d-self x)) (*-zeroʳ k)
  ; d-sym = λ x y → cong (k *_) (d-sym x y)
  ; strong = λ x y z → ≤-trans (*-monoʳ-≤ k (strong x y z)) (≤-reflexive (*-distribˡ-⊔ k (d x y) (d y z))) }
  where open Ultrametric U

private
  ⊔-four : ∀ a b c e → (a ⊔ b) ⊔ (c ⊔ e) ≤ (a ⊔ c) ⊔ (b ⊔ e)
  ⊔-four a b c e = ⊔-lub (⊔-mono-≤ (m≤m⊔n a c) (m≤m⊔n b e)) (⊔-mono-≤ (m≤n⊔m a c) (m≤n⊔m b e))

product : ∀ {a b} {A : Set a} {B : Set b} → Ultrametric A → Ultrametric B → Ultrametric (A × B)
product U V = record
  { d = λ { (x , u) (y , v) → U.d x y ⊔ V.d u v }
  ; d-self = λ { (x , u) → cong₂ _⊔_ (U.d-self x) (V.d-self u) }
  ; d-sym = λ { (x , u) (y , v) → cong₂ _⊔_ (U.d-sym x y) (V.d-sym u v) }
  ; strong = λ { (x , u) (y , v) (z , w) → ≤-trans (⊔-mono-≤ (U.strong x y z) (V.strong u v w))
      (⊔-four (U.d x y) (U.d y z) (V.d u v) (V.d v w)) } }
  where module U = Ultrametric U ; module V = Ultrametric V
