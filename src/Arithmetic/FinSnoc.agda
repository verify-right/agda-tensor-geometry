{-# OPTIONS --safe --without-K #-}
-- Appending to a finite family, and its relation to prepending.
--
-- `snoc f y` appends y after f : Fin k → X. The rotation `rot : Fin (suc k) → Fin (suc k)` sends the old
-- indices q to fs q and the last index to fz, so that snoc f y = cons y f ∘ rot (`snoc-rot`); `rot` is injective.
-- Use: a determinant on columns (f, y) is a column reindexing of the determinant on (y, f).
module Arithmetic.FinSnoc where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Arithmetic.FiniteFunctionSearch using (cons)

snoc : ∀ {k} {X : Set} → (Fin k → X) → X → Fin (suc k) → X
snoc {zero} f y _ = y
snoc {suc k} f y fz = f fz
snoc {suc k} f y (fs i) = snoc (λ q → f (fs q)) y i

bump : ∀ {k} → Fin (suc k) → Fin (suc (suc k))
bump fz = fz
bump (fs t) = fs (fs t)

rot : ∀ {k} → Fin (suc k) → Fin (suc k)
rot {zero} _ = fz
rot {suc k} fz = fs fz
rot {suc k} (fs q) = bump (rot q)

snoc-rot : ∀ {k} {X : Set} (f : Fin k → X) (y : X) (q : Fin (suc k)) → snoc f y q ≡ cons y f (rot q)
snoc-rot {zero} f y fz = refl
snoc-rot {suc k} f y fz = refl
snoc-rot {suc k} f y (fs q) = trans′ (snoc-rot (λ i → f (fs i)) y q) (cons-bump (rot q))
  where
    trans′ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
    trans′ refl e = e
    cons-bump : ∀ t → cons y (λ i → f (fs i)) t ≡ cons y f (bump t)
    cons-bump fz = refl
    cons-bump (fs t) = refl

bump-inj : ∀ {k} {s t : Fin (suc k)} → bump s ≡ bump t → s ≡ t
bump-inj {s = fz} {fz} e = refl
bump-inj {s = fs s} {fs t} refl = refl

bump-≢-1 : ∀ {k} (t : Fin (suc k)) → bump t ≢ fs fz
bump-≢-1 fz ()
bump-≢-1 (fs t) ()

rot-inj : ∀ {k} {p q : Fin (suc k)} → rot p ≡ rot q → p ≡ q
rot-inj {zero} {fz} {fz} _ = refl
rot-inj {suc k} {fz} {fz} _ = refl
rot-inj {suc k} {fz} {fs q} e with bump-≢-1 (rot q) (sym′ e)
  where sym′ : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
        sym′ refl = refl
... | ()
rot-inj {suc k} {fs p} {fz} e with bump-≢-1 (rot p) e
... | ()
rot-inj {suc k} {fs p} {fs q} e = cong fs (rot-inj (bump-inj e))

-- Appending the value of a global sequence g keeps the family equal to g on indices.
snoc-agree : ∀ {k} {X : Set} (f : Fin k → X) (g : ℕ → X) (y : X) →
  (∀ q → f q ≡ g (toℕ q)) → g k ≡ y → ∀ q → snoc f y q ≡ g (toℕ q)
snoc-agree {zero} f g y e gy fz = sym′ gy
  where sym′ : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
        sym′ refl = refl
snoc-agree {suc k} f g y e gy fz = e fz
snoc-agree {suc k} f g y e gy (fs q) = snoc-agree (λ i → f (fs i)) (λ i → g (suc i)) y (λ i → e (fs i)) gy q
