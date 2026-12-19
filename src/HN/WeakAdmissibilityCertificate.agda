{-# OPTIONS --safe --without-K #-}
-- Finite certificates of weak admissibility.
--
-- An interval [a,b] of a valued lattice is weakly admissible (`HN.WeakAdmissibility`) when
-- tH x − tH a ≤ tN x − tN a for every x in it, with equality at b.  A certificate is a finite list xs that
-- covers the interval up to ≈ (every x with a ≤ x ≤ b is ≈ some entry), together with
--   `Checks`: tH y − tH a ≤ tN y − tN a for every entry y that lies in the interval, and the total equation.
-- `certify` turns a certificate into `WeaklyAdmissible a b`, hence (by `weakly-admissible⇒`) into semistability of
-- D = tH − tN at slope 0.  Checking is a finite computation over xs; the covering list is supplied by the lattice
-- (for example a list of all flags of a finite model).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.WeakAdmissibilityCertificate {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Integer.Base using (ℤ; _+_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict)
import HN.WeakAdmissibility L as WA

private
  find : ∀ {x} {xs : List A} {Q : A → Set} → Any (x ≈_) xs → All Q xs → Σ A (λ y → x ≈ y × Q y)
  find (here p) (q ∷ _) = _ , p , q
  find (there p) (_ ∷ qs) = find p qs

  slope-form : ∀ hx ha nx na → (hx - nx) ≤ᶻ (ha - na) → hx - ha ≤ᶻ nx - na
  slope-form hx ha nx na h = ZP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (id hx ha nx na) (ZP.i≤j⇒0≤j-i h))
    where id : ∀ hx ha nx na → (ha - na) - (hx - nx) ≡ (nx - na) - (hx - ha)
          id = solve-∀

module _ (V : Valuation) (strict : Strict V) (tH tN : A → ℤ)
         (D-cong : ∀ {x y} → x ≈ y → tH x - tN x ≡ tH y - tN y)
         (D-super : ∀ x y → (tH x - tN x) + (tH y - tN y) ≤ᶻ (tH (x ∧ y) - tN (x ∧ y)) + (tH (x ∨ y) - tN (x ∨ y)))
         where
  open WA.Core V strict tH tN D-cong D-super

  Covers : A → A → List A → Set (c ⊔ ℓ₁ ⊔ ℓ₂)
  Covers a b xs = ∀ x → a ≤ x → x ≤ b → Any (x ≈_) xs

  -- every entry y satisfies D y ≤ D a, i.e. tH y − tH a ≤ tN y − tN a
  Checks : A → List A → Set _
  Checks a xs = All (λ y → D y ≤ᶻ D a) xs

  certify : ∀ {a b xs} → Covers a b xs → Checks a xs → tH b - tH a ≡ tN b - tN a → WeaklyAdmissible a b
  certify {a} {b} {xs} cov chk eq = le , eq
    where
    le : ∀ x → a ≤ x → x ≤ b → tH x - tH a ≤ᶻ tN x - tN a
    le x ax xb with find (cov x ax xb) chk
    ... | y , x≈y , dy = slope-form (tH x) (tH a) (tN x) (tN a) (ZP.≤-trans (ZP.≤-reflexive (D-cong x≈y)) dy)
