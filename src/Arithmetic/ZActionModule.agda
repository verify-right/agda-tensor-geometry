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

-- an abelian group with a ℤ-action as a ℤ-module
toZModule : ∀ {c ℓ} {V : AbelianGroup c ℓ} → ZAction V → ZModuleₛ c ℓ
toZModule {V = V} Z = record
  { setoid  = setoid ; _⊕_ = _∙_ ; 0v = ε ; _∙_ = _·_
  ; ⊕-cong  = ∙-cong ; ∙-cong = ·-cong
  ; ⊕-assoc = assoc ; ⊕-idˡ = identityˡ ; ⊕-idʳ = identityʳ
  ; ∙-dist  = ·-dist ; ∙-zero = ·-zero ; ∙-mul = ·-mul ; ∙-one = ·-one }
  where
  open AbelianGroup V
  open ZAction Z

-- the pointwise action on functions X → V
functionAction : ∀ {c ℓ} (X : Set) {V : AbelianGroup c ℓ} → ZAction V → ZAction (PW-Ab.abelianGroup X V)
functionAction X Z = record
  { _·_    = λ k f x → k · f x
  ; ·-cong = λ k p x → ·-cong k (p x)
  ; ·-dist = λ k f g x → ·-dist k (f x) (g x)
  ; ·-zero = λ k x → ·-zero k
  ; ·-mul  = λ k m f x → ·-mul k m (f x)
  ; ·-one  = λ f x → ·-one (f x)
  ; ·-neg  = λ f x → ·-neg (f x) }
  where open ZAction Z

-- functions X → V as a ℤ-module, with pointwise equality
pointwise : ∀ {c ℓ} (X : Set) (V : AbelianGroup c ℓ) → ZAction V → ZModuleₛ c ℓ
pointwise X V Z = toZModule (functionAction X Z)
