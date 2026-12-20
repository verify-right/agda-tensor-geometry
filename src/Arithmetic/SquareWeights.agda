{-# OPTIONS --safe --without-K #-}
-- Entrywise inverses of node weights, and their behaviour under the legwise (Kronecker) product.
--
-- `Arithmetic.SquareFilterExponent` uses Vandermonde-style node weights ω_ℓ where pairwise node differences
-- are ring units; this is what lets its filter identity cancel one weight against the centre coefficient
-- (`Arithmetic.EqualitySelector.extraction`, used by `Filter.At.survives`/`vanishes`). Here a `Weight` packages
-- an entrywise inverse as supplied data, not as a derived matrix inverse — only the single-entry equation
-- entry ℓ · inverse ℓ ≈ 1 is assumed, never a construction of a two-sided matrix inverse. This is weaker than,
-- and reusable before, a full Vandermonde inverse: `Arithmetic.VandermondeInverse.NV` is a special case where
-- `inverse` is a sum over Lagrange coefficients instead of a single ring element.
--
-- Two results:
--   (a) `cancel`, `cancel′` — matching labels (propositional equality) cancel to 1#, in either order.
--   (b) `_⊗w_`, `kronWeight` — the legwise/Kronecker product of two weight structures again carries a
--       supplied entrywise inverse, for the product label type and for `Data.Fin.Base.combine` indices, the
--       index scheme of `Matrix.KroneckerMinor`'s A ⊗ B.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareWeights {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; 1#; refl; sym; trans; *-cong; *-assoc; *-comm; *-identityˡ)
open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_; uncurry)
open import Data.Nat.Base using () renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Relation.Binary.PropositionalEquality using (_≡_; cong₂) renaming (refl to ≡-refl)

------------------------------------------------------------------------
-- A weight with a supplied entrywise inverse.

record Weight {a} (Lbl : Set a) : Set (c ⊔ ℓ ⊔ a) where
  field
    entry     : Lbl → Carrier
    inverse   : Lbl → Carrier
    *-inverse : ∀ ℓ → entry ℓ * inverse ℓ ≈ 1#

open Weight public

------------------------------------------------------------------------
-- (a) Cancellation on matching labels.

-- entry ℓ₁ · inverse ℓ₂ ≈ 1#  when the labels match.
cancel : ∀ {a} {Lbl : Set a} (w : Weight Lbl) {ℓ₁ ℓ₂ : Lbl} → ℓ₁ ≡ ℓ₂ → entry w ℓ₁ * inverse w ℓ₂ ≈ 1#
cancel w {ℓ₁} ≡-refl = *-inverse w ℓ₁

-- The same, with the inverse on the left.
cancel′ : ∀ {a} {Lbl : Set a} (w : Weight Lbl) {ℓ₁ ℓ₂ : Lbl} → ℓ₁ ≡ ℓ₂ → inverse w ℓ₁ * entry w ℓ₂ ≈ 1#
cancel′ w {ℓ₁} ≡-refl = trans (*-comm (inverse w ℓ₁) (entry w ℓ₁)) (*-inverse w ℓ₁)

------------------------------------------------------------------------
-- A reusable rearrangement: (x·y)·(x′·y′) ≈ (x·x′)·(y·y′).

private
  interchange : ∀ x y x′ y′ → (x * y) * (x′ * y′) ≈ (x * x′) * (y * y′)
  interchange x y x′ y′ = begin
    (x * y) * (x′ * y′)   ≈⟨ *-assoc x y (x′ * y′) ⟩
    x * (y * (x′ * y′))   ≈⟨ *-cong refl (sym (*-assoc y x′ y′)) ⟩
    x * ((y * x′) * y′)   ≈⟨ *-cong refl (*-cong (*-comm y x′) refl) ⟩
    x * ((x′ * y) * y′)   ≈⟨ *-cong refl (*-assoc x′ y y′) ⟩
    x * (x′ * (y * y′))   ≈⟨ sym (*-assoc x x′ (y * y′)) ⟩
    (x * x′) * (y * y′)   ∎
    where open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

  both-one : ∀ x y → x ≈ 1# → y ≈ 1# → x * y ≈ 1#
  both-one x y ex ey = trans (*-cong ex ey) (*-identityˡ 1#)

------------------------------------------------------------------------
-- (b) The legwise/Kronecker product inherits supplied inverses.

-- The product weight on the Cartesian product of labels.
_⊗w_ : ∀ {a a′} {L₁ : Set a} {L₂ : Set a′} → Weight L₁ → Weight L₂ → Weight (L₁ × L₂)
_⊗w_ {L₁ = L₁} {L₂} w₁ w₂ = record
  { entry     = λ (ℓ₁ , ℓ₂) → entry w₁ ℓ₁ * entry w₂ ℓ₂
  ; inverse   = λ (ℓ₁ , ℓ₂) → inverse w₁ ℓ₁ * inverse w₂ ℓ₂
  ; *-inverse = λ (ℓ₁ , ℓ₂) →
      trans (interchange (entry w₁ ℓ₁) (entry w₂ ℓ₂) (inverse w₁ ℓ₁) (inverse w₂ ℓ₂))
            (both-one (entry w₁ ℓ₁ * inverse w₁ ℓ₁) (entry w₂ ℓ₂ * inverse w₂ ℓ₂) (*-inverse w₁ ℓ₁) (*-inverse w₂ ℓ₂))
  }

-- The same product, indexed by `Fin m × Fin p` through `combine`/`remQuot` (`Matrix.KroneckerMinor`'s indexing
-- scheme for A ⊗ B). Its entry/inverse at `combine a b` are exactly the componentwise products, by
-- `remQuot-combine`, so no new inverse equation is needed beyond `_⊗w_`'s.
kronWeight : ∀ {m p} → Weight (Fin m) → Weight (Fin p) → Weight (Fin (m ℕ* p))
kronWeight {m} {p} w₁ w₂ = record
  { entry     = λ x → entry prod (remQuot {m} p x)
  ; inverse   = λ x → inverse prod (remQuot {m} p x)
  ; *-inverse = λ x → *-inverse prod (remQuot {m} p x)
  }
  where prod = w₁ ⊗w w₂

kronWeight-combine : ∀ {m p} (w₁ : Weight (Fin m)) (w₂ : Weight (Fin p)) (a : Fin m) (b : Fin p) →
  entry (kronWeight w₁ w₂) (combine a b) ≈ entry w₁ a * entry w₂ b
kronWeight-combine {m} {p} w₁ w₂ a b =
  CommutativeRing.reflexive R (cong₂ (λ u v → entry w₁ u * entry w₂ v) p₁ p₂)
  where
  open import Data.Product.Base using (proj₁; proj₂)
  open import Relation.Binary.PropositionalEquality using (cong)
  rq-eq = remQuot-combine {m} {p} a b
  p₁ : proj₁ (remQuot {m} p (combine a b)) ≡ a
  p₁ = cong proj₁ rq-eq
  p₂ : proj₂ (remQuot {m} p (combine a b)) ≡ b
  p₂ = cong proj₂ rq-eq

kronWeight-inverse-combine : ∀ {m p} (w₁ : Weight (Fin m)) (w₂ : Weight (Fin p)) (a : Fin m) (b : Fin p) →
  inverse (kronWeight w₁ w₂) (combine a b) ≈ inverse w₁ a * inverse w₂ b
kronWeight-inverse-combine {m} {p} w₁ w₂ a b =
  CommutativeRing.reflexive R (cong₂ (λ u v → inverse w₁ u * inverse w₂ v) p₁ p₂)
  where
  open import Data.Product.Base using (proj₁; proj₂)
  open import Relation.Binary.PropositionalEquality using (cong)
  rq-eq = remQuot-combine {m} {p} a b
  p₁ : proj₁ (remQuot {m} p (combine a b)) ≡ a
  p₁ = cong proj₁ rq-eq
  p₂ : proj₂ (remQuot {m} p (combine a b)) ≡ b
  p₂ = cong proj₂ rq-eq
