{-# OPTIONS --safe --without-K #-}
-- Finite subdivision dichotomy with abstract parameters.  A subdivision tree splits the current row set
-- Γ by a row f into the children Γ ∪ {f} and Γ ∪ {−f}; every leaf carries either a point of type Pt
-- (an approximate model found in its cell) or a refutation of its row set.  Running the tree eliminates
-- the cuts bottom-up with `Algebra.PolyCertCone.cut-elim`: the result is a point from some leaf or a
-- refutation of the root rows.  Nothing here depends on the grid, on compactness, or on the size of the
-- tree; the grid and the leaf certificate are supplied by the client (the leaf construction of
-- HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension", is not formalized here).
module Algebra.PolyCertTree where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.PolyCertCone
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level; _⊔_)

module _ {c ℓ p} (K : CommutativeRing c ℓ) {I : Set} (x : I → CommutativeRing.Carrier K) (Pt : Set p) where
  open CommutativeRing K

  Cone-mono : ∀ {Γ Γ′ : Carrier → Set (c ⊔ ℓ)} → (∀ {g} → Γ g → Γ′ g) → ∀ {q} → Cone K x Γ q → Cone K x Γ′ q
  Cone-mono m (row r) = row (m r)
  Cone-mono m one = one
  Cone-mono m (add a b) = add (Cone-mono m a) (Cone-mono m b)
  Cone-mono m (mulN n a) = mulN n (Cone-mono m a)
  Cone-mono m (resp e a) = resp e (Cone-mono m a)

  data Tree (Γ : Carrier → Set (c ⊔ ℓ)) : Set (c ⊔ ℓ ⊔ p) where
    leaf : Pt ⊎ Ref K x Γ → Tree Γ
    cut : ∀ f → Tree (_+row_ K x Γ f) → Tree (_+row_ K x Γ (- f)) → Tree Γ

  private
    combine : ∀ {Γ f} → (∀ i → Cone K x Γ (x i - 1#)) →
      Pt ⊎ Ref K x (_+row_ K x Γ f) → Pt ⊎ Ref K x (_+row_ K x Γ (- f)) → Pt ⊎ Ref K x Γ
    combine low (inj₁ pt) _ = inj₁ pt
    combine low (inj₂ r₁) (inj₁ pt) = inj₁ pt
    combine low (inj₂ r₁) (inj₂ r₂) = inj₂ (cut-elim K x low r₁ r₂)

  -- dichotomy: a point in some cell, or a refutation of the root rows
  run : ∀ {Γ} → (∀ i → Cone K x Γ (x i - 1#)) → Tree Γ → Pt ⊎ Ref K x Γ
  run low (leaf r) = r
  run {Γ} low (cut f t₁ t₂) =
    combine low (run (λ i → Cone-mono old (low i)) t₁) (run (λ i → Cone-mono old (low i)) t₂)

  -- size of the tree: number of leaves
  leaves : ∀ {Γ} → Tree Γ → ℕ
  leaves (leaf _) = 1
  leaves (cut f t₁ t₂) = leaves t₁ ℕ.+ leaves t₂
