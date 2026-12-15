{-# OPTIONS --safe --without-K #-}
-- Greatest and least minimizers of a submodular ℕ-valued function on a lattice.
--
-- If f (x ∧ y) + f (x ∨ y) ≤ f x + f y and m is the minimum of f, the minimizers
-- {x | f x = m} are closed under ∧ and ∨ (`minimizer-∧`, `minimizer-∨`): both values are
-- ≥ m and sum to ≤ m + m. A finite list covering all minimizers therefore has a join which is
-- again a minimizer and which is the greatest one; its meet is the least. Both are
-- characterized by a universal property (`Greatest`, `Least`), so they are unique up to ≈ and
-- independent of the enumeration order (`greatest-unique`, `least-unique`).
-- The producer (`argmin`, a list scan) is separate from the certificate: `greatest-of-cover`
-- needs only the value m with `Optimum m`, one minimizer and a list containing all minimizers.
-- A lattice automorphism preserving f carries the greatest/least minimizer to itself up to ≈
-- (`greatest-equivariant`).
-- Source: the Polishchuk–Ryan construction of a canonical extremal minimizer
-- (almost-invariant-subspaces, `KPLattice/FiniteRank.lean`); here ℕ-valued and enumerative.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Optimize.Extremal {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; _+_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (_≟_; ≰⇒≥; ≤-refl; ≤-trans; ≤-antisym; ≤-reflexive; +-cancelˡ-≤; +-cancelʳ-≤; +-mono-≤; _≤?_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Submodular L using (Submod)

-- Membership up to ≈.
data _∈_ (x : A) : List A → Set (c ⊔ ℓ₁) where
  here  : ∀ {y ys} → x ≈ y → x ∈ (y ∷ ys)
  there : ∀ {y ys} → x ∈ ys → x ∈ (y ∷ ys)

module _ (f : A → ℕ) (f-cong : ∀ {x y} → x ≈ y → f x ≡ f y) (sub : Submod f) where

  -- m is the minimum value of f.
  Optimum : ℕ → Set c
  Optimum m = ∀ x → m ≤ₙ f x

  module _ {m} (opt : Optimum m) where

    minimizer-∧ : ∀ {x y} → f x ≡ m → f y ≡ m → f (x ∧ y) ≡ m
    minimizer-∧ {x} {y} fx fy = ≤-antisym ≤m (opt _)
      where
      s : f (x ∧ y) + f (x ∨ y) ≤ₙ m + m
      s = ≤-trans (sub x y) (≤-reflexive (PE.cong₂ _+_ fx fy))
      ≤m : f (x ∧ y) ≤ₙ m
      ≤m = +-cancelʳ-≤ m _ _ (≤-trans (+-mono-≤ ≤-refl (opt (x ∨ y))) s)

    minimizer-∨ : ∀ {x y} → f x ≡ m → f y ≡ m → f (x ∨ y) ≡ m
    minimizer-∨ {x} {y} fx fy = ≤-antisym ≤m (opt _)
      where
      s : f (x ∧ y) + f (x ∨ y) ≤ₙ m + m
      s = ≤-trans (sub x y) (≤-reflexive (PE.cong₂ _+_ fx fy))
      ≤m : f (x ∨ y) ≤ₙ m
      ≤m = +-cancelˡ-≤ m _ _ (≤-trans (+-mono-≤ (opt (x ∧ y)) ≤-refl) s)

    -- Universal properties.
    Greatest : A → Set (c ⊔ ℓ₂)
    Greatest g = f g ≡ m × (∀ y → f y ≡ m → y ≤ g)

    Least : A → Set (c ⊔ ℓ₂)
    Least g = f g ≡ m × (∀ y → f y ≡ m → g ≤ y)

    greatest-unique : ∀ {g g′} → Greatest g → Greatest g′ → g ≈ g′
    greatest-unique (fg , up) (fg′ , up′) = antisym (up′ _ fg) (up _ fg′)

    least-unique : ∀ {g g′} → Least g → Least g′ → g ≈ g′
    least-unique (fg , lo) (fg′ , lo′) = antisym (lo _ fg′) (lo′ _ fg)

    -- The join / meet of a finite family of minimizers.
    joinAll meetAll : A → List A → A
    joinAll x []       = x
    joinAll x (y ∷ ys) = y ∨ joinAll x ys
    meetAll x []       = x
    meetAll x (y ∷ ys) = y ∧ meetAll x ys

    joinAll-min : ∀ {x ys} → f x ≡ m → All (λ y → f y ≡ m) ys → f (joinAll x ys) ≡ m
    joinAll-min fx []         = fx
    joinAll-min fx (fy ∷ fys) = minimizer-∨ fy (joinAll-min fx fys)

    meetAll-min : ∀ {x ys} → f x ≡ m → All (λ y → f y ≡ m) ys → f (meetAll x ys) ≡ m
    meetAll-min fx []         = fx
    meetAll-min fx (fy ∷ fys) = minimizer-∧ fy (meetAll-min fx fys)

    joinAll-upper : ∀ {x y ys} → y ∈ ys → y ≤ joinAll x ys
    joinAll-upper (here e)  = trans (reflexive e) (x≤x∨y _ _)
    joinAll-upper (there h) = trans (joinAll-upper h) (y≤x∨y _ _)

    meetAll-lower : ∀ {x y ys} → y ∈ ys → meetAll x ys ≤ y
    meetAll-lower (here e)  = trans (x∧y≤x _ _) (reflexive (Eq.sym e))
    meetAll-lower (there h) = trans (x∧y≤y _ _) (meetAll-lower h)

    -- A list of minimizers covering all minimizers gives both extremal minimizers.
    module _ {x₀ ms} (fx₀ : f x₀ ≡ m) (all : All (λ y → f y ≡ m) ms)
             (cover : ∀ y → f y ≡ m → y ∈ ms) where

      greatest-of-cover : Σ A Greatest
      greatest-of-cover = joinAll x₀ ms , joinAll-min fx₀ all , λ y fy → joinAll-upper (cover y fy)

      least-of-cover : Σ A Least
      least-of-cover = meetAll x₀ ms , meetAll-min fx₀ all , λ y fy → meetAll-lower (cover y fy)

  ------------------------------------------------------------------
  -- Producer: scan an enumeration.

  argmin : ∀ x xs → Σ A (λ a → a ∈ (x ∷ xs) × ∀ y → y ∈ (x ∷ xs) → f a ≤ₙ f y)
  argmin x [] = x , here Eq.refl , λ { y (here e) → ≤-reflexive (f-cong (Eq.sym e)) }
  argmin x (y ∷ ys) with argmin y ys
  ... | a , a∈ , least with f x ≤? f a
  ...   | yes fx≤ = x , here Eq.refl , λ { z (here e) → ≤-reflexive (f-cong (Eq.sym e))
                                         ; z (there h) → ≤-trans fx≤ (least z h) }
  ...   | no ¬fx≤ = a , there a∈ , λ { z (here e) → ≤-trans (≰⇒≥ ¬fx≤) (≤-reflexive (PE.sym (f-cong e)))
                                       ; z (there h) → least z h }

  -- Keep the elements with value m.
  minimizers : ℕ → List A → List A
  minimizers m [] = []
  minimizers m (x ∷ xs) with f x ≟ m
  ... | yes _ = x ∷ minimizers m xs
  ... | no _  = minimizers m xs

  minimizers-all : ∀ m xs → All (λ y → f y ≡ m) (minimizers m xs)
  minimizers-all m [] = []
  minimizers-all m (x ∷ xs) with f x ≟ m
  ... | yes e = e ∷ minimizers-all m xs
  ... | no _  = minimizers-all m xs

  minimizers-cover : ∀ m {xs y} → y ∈ xs → f y ≡ m → y ∈ minimizers m xs
  minimizers-cover m {x ∷ xs} {y} (here e) fy with f x ≟ m
  ... | yes _ = here e
  ... | no ¬p = ⊥-elim (¬p (PE.trans (PE.sym (f-cong e)) fy))
  minimizers-cover m {x ∷ xs} (there h) fy with f x ≟ m
  ... | yes _ = there (minimizers-cover m h fy)
  ... | no _  = minimizers-cover m h fy

  ------------------------------------------------------------------
  -- Canonical result for an explicitly enumerated lattice.

  record Extremal : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      minimum  : ℕ
      optimum  : Optimum minimum
      greatest : A
      is-greatest : Greatest optimum greatest
      least    : A
      is-least : Least optimum least

  -- `cover : every element occurs in the list x₀ ∷ xs`. The minimum is computed by `argmin`,
  -- then all minimizers are collected, and joined / met.
  extremal : ∀ x₀ xs → (∀ y → y ∈ (x₀ ∷ xs)) → Extremal
  extremal x₀ xs cover = record
    { minimum = f a
    ; optimum = opt
    ; greatest = proj₁ gr ; is-greatest = proj₂ gr
    ; least = proj₁ le ; is-least = proj₂ le
    }
    where
    best = argmin x₀ xs
    a = proj₁ best
    opt : Optimum (f a)
    opt y = proj₂ (proj₂ best) y (cover y)
    ms = minimizers (f a) (x₀ ∷ xs)
    all = minimizers-all (f a) (x₀ ∷ xs)
    cov : ∀ y → f y ≡ f a → y ∈ ms
    cov y fy = minimizers-cover (f a) (cover y) fy
    a∈ms : a ∈ ms
    a∈ms = minimizers-cover (f a) (proj₁ (proj₂ best)) PE.refl
    gr = greatest-of-cover opt {a} {ms} PE.refl all cov
    le = least-of-cover opt {a} {ms} PE.refl all cov

  ------------------------------------------------------------------
  -- Equivariance.

  record Aut : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      fun inv : A → A
      mono : ∀ {x y} → x ≤ y → fun x ≤ fun y
      inv-right : ∀ y → fun (inv y) ≈ y
      f-pres : ∀ x → f (fun x) ≡ f x

  module _ {m} (opt : Optimum m) (σ : Aut) where
    open Aut σ

    inv-min : ∀ {y} → f y ≡ m → f (inv y) ≡ m
    inv-min {y} fy = PE.trans (PE.sym (f-pres (inv y))) (PE.trans (f-cong (inv-right y)) fy)

    greatest-equivariant : ∀ {g} → Greatest opt g → Greatest opt (fun g)
    greatest-equivariant (fg , up) = PE.trans (f-pres _) fg ,
      λ y fy → trans (reflexive (Eq.sym (inv-right y))) (mono (up _ (inv-min fy)))

    least-equivariant : ∀ {g} → Least opt g → Least opt (fun g)
    least-equivariant (fg , lo) = PE.trans (f-pres _) fg ,
      λ y fy → trans (mono (lo _ (inv-min fy))) (reflexive (inv-right y))
