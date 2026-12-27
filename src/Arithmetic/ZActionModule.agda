{-# OPTIONS --safe --without-K #-}

-- ℤ-module structure on a function space into an abelian group.
--
-- A `ZAction V` is an action of ℤ on an abelian group V, k · x, compatible with the group
-- operations (the laws of `Arithmetic.StraighteningSetoid.ZModuleₛ`) and with negation,
-- (-1) · x ≈ x⁻¹.  Every abelian group has such an action (iterated sum); it is taken as
-- data here so that clients may use a given one, e.g. the multiplication on ℤ.  Functions
-- X → V form a `ZModuleₛ` under the pointwise equality, so no function extensionality is
-- needed.  Reference: James, LNM 682, §8 (straightening takes place in the ℤ-module M^λ).

module Arithmetic.ZActionModule where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Integer.Base using (ℤ; _*_; -[1+_]) renaming (+_ to pos)
open import Level using (Level; _⊔_)
import Algebra.Construct.Pointwise as PW-Ab
open import Arithmetic.StraighteningSetoid using (ZModuleₛ)

record ZAction {c ℓ} (V : AbelianGroup c ℓ) : Set (c ⊔ ℓ) where
  open AbelianGroup V using (Carrier; _≈_; _∙_; ε; _⁻¹)
  infixr 7 _·_
  field
    _·_      : ℤ → Carrier → Carrier
    ·-cong   : ∀ k {x y} → x ≈ y → (k · x) ≈ (k · y)
    ·-dist   : ∀ k x y → (k · (x ∙ y)) ≈ ((k · x) ∙ (k · y))
    ·-zero   : ∀ k → (k · ε) ≈ ε
    ·-mul    : ∀ k m x → ((k * m) · x) ≈ (k · (m · x))
    ·-one    : ∀ x → (pos 1 · x) ≈ x
    ·-neg    : ∀ x → (-[1+ 0 ] · x) ≈ (x ⁻¹)

-- functions X → V as a ℤ-module, with pointwise equality
pointwise : ∀ {c ℓ} (X : Set) (V : AbelianGroup c ℓ) → ZAction V → ZModuleₛ (c) ℓ
pointwise X V Z = record
  { setoid  = AbelianGroup.setoid W
  ; _⊕_     = AbelianGroup._∙_ W
  ; 0v      = AbelianGroup.ε W
  ; _∙_     = λ k f x → k · f x
  ; ⊕-cong  = AbelianGroup.∙-cong W
  ; ∙-cong  = λ k p x → ·-cong k (p x)
  ; ⊕-assoc = AbelianGroup.assoc W
  ; ⊕-idˡ   = AbelianGroup.identityˡ W
  ; ⊕-idʳ   = AbelianGroup.identityʳ W
  ; ∙-dist  = λ k f g x → ·-dist k (f x) (g x)
  ; ∙-zero  = λ k x → ·-zero k
  ; ∙-mul   = λ k m f x → ·-mul k m (f x)
  ; ∙-one   = λ f x → ·-one (f x)
  }
  where
  W = PW-Ab.abelianGroup X V
  open ZAction Z
