{-# OPTIONS --safe --without-K #-}
-- Gradings of coordinate modules Rⁿ and homogeneous maps.
--
-- A grading is δ : Fin n → ℤ. A vector x is supported in degree a (`Supp δ a x`) if xᵢ ≈ 0 whenever δ i ≠ a.
-- A map f is homogeneous with degree shift s : ℤ → ℤ (`Homog δ δ′ s f`) if it sends vectors supported in degree a
-- to vectors supported in degree s a. A differential has shift `suc`, a contracting homotopy `pred`.
-- Homogeneity is closed under composition (`homog-∘`), sums (`homog-+`) and pointwise equal shifts (`homog-shift`).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.Graded {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Data.Fin.Base using (Fin)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Level using (_⊔_)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; _∘ₐ_)
open import Algebra.MatrixContraction R using (V)

Deg : ℕ → Set
Deg n = Fin n → ℤ

Supp : ∀ {n} → Deg n → ℤ → (Fin n → Carrier) → Set ℓ
Supp δ a x = ∀ i → ¬ δ i P.≡ a → x i ≈ 0#

Homog : ∀ {m n} → Deg m → Deg n → (ℤ → ℤ) → AddMap (V m) (V n) → Set (c ⊔ ℓ)
Homog δ δ′ s f = ∀ a x → Supp δ a x → Supp δ′ (s a) (f ⟨$⟩ x)

supp-≡ : ∀ {n} {δ : Deg n} {a b x} → a P.≡ b → Supp δ a x → Supp δ b x
supp-≡ P.refl sx = sx

supp-≈ : ∀ {n} {δ : Deg n} {a} {x y : Fin n → Carrier} → (∀ i → x i ≈ y i) → Supp δ a x → Supp δ a y
supp-≈ e sx i ne = trans (sym (e i)) (sx i ne)

supp-+ : ∀ {n} {δ : Deg n} {a} {x y : Fin n → Carrier} → Supp δ a x → Supp δ a y → Supp δ a (λ i → x i + y i)
supp-+ sx sy i ne = trans (+-cong (sx i ne) (sy i ne)) (+-identityʳ 0#)

supp-neg : ∀ {n} {δ : Deg n} {a} {x : Fin n → Carrier} → Supp δ a x → Supp δ a (λ i → - x i)
supp-neg sx i ne = trans (-‿cong (sx i ne)) (Algebra.Properties.Ring.-0#≈0# ring)
  where import Algebra.Properties.Ring

homog-∘ : ∀ {k m n} {δ₁ : Deg k} {δ₂ : Deg m} {δ₃ : Deg n} {s₁ s₂} {g : AddMap (V m) (V n)} {f : AddMap (V k) (V m)} →
  Homog δ₂ δ₃ s₂ g → Homog δ₁ δ₂ s₁ f → Homog δ₁ δ₃ (s₂ ∘ s₁) (g ∘ₐ f)
homog-∘ hg hf a x sx = hg _ _ (hf a x sx)

homog-shift : ∀ {m n} {δ : Deg m} {δ′ : Deg n} {s s′} {f : AddMap (V m) (V n)} → (∀ a → s a P.≡ s′ a) →
  Homog δ δ′ s f → Homog δ δ′ s′ f
homog-shift e hf a x sx = supp-≡ (e a) (hf a x sx)

-- Pointwise sums of homogeneous maps with equal shifts.
homog-+ : ∀ {m n} {δ : Deg m} {δ′ : Deg n} {s} (f g : AddMap (V m) (V n)) →
  Homog δ δ′ s f → Homog δ δ′ s g → ∀ a x → Supp δ a x → Supp δ′ (s a) (λ i → (f ⟨$⟩ x) i + (g ⟨$⟩ x) i)
homog-+ f g hf hg a x sx = supp-+ (hf a x sx) (hg a x sx)

-- The zero vector is supported in every degree.
supp-0 : ∀ {n} {δ : Deg n} {a} → Supp δ a (λ _ → 0#)
supp-0 i _ = refl

-- A special contraction is graded if ι and π preserve degree and h lowers it by one.
open import Data.Integer.Base using (pred)
open import Algebra.SpecialContraction using (SpecialContraction; idMap; zeroMap)
import Algebra.SpecialContraction as SC

record GradedContraction {m n} {d : AddMap (V m) (V m)} {dN : AddMap (V n) (V n)}
    (K : SpecialContraction (V m) (V n) d dN) (δ : Deg m) (δN : Deg n) : Set (c ⊔ ℓ) where
  field
    ι-hom : Homog δN δ (λ a → a) (SpecialContraction.ι K)
    π-hom : Homog δ δN (λ a → a) (SpecialContraction.π K)
    h-hom : Homog δ δ pred (SpecialContraction.h K)

zero-hom : ∀ {n} {δ δ′ : Deg n} {s} → Homog δ δ′ s (zeroMap {M = V n})
zero-hom a x sx = supp-0

refl-graded : ∀ {n} {d : AddMap (V n) (V n)} (δ : Deg n) → GradedContraction (SC.refl {M = V n} d) δ δ
refl-graded δ = record { ι-hom = λ a x sx → sx ; π-hom = λ a x sx → sx ; h-hom = zero-hom }

iso-graded : ∀ {n} {d : AddMap (V n) (V n)} {φ ψ : AddMap (V n) (V n)} {ψφ φψ} (δ δ′ : Deg n) →
  Homog δ′ δ (λ a → a) φ → Homog δ δ′ (λ a → a) ψ → GradedContraction (SC.Iso.contraction d φ ψ ψφ φψ) δ δ′
iso-graded δ δ′ hφ hψ = record { ι-hom = hφ ; π-hom = hψ ; h-hom = zero-hom }

compose-graded : ∀ {m n p} {d : AddMap (V m) (V m)} {dN : AddMap (V n) (V n)} {dP : AddMap (V p) (V p)}
  {c₁ : SpecialContraction (V m) (V n) d dN} {c₂ : SpecialContraction (V n) (V p) dN dP} {δ δN δP} →
  GradedContraction c₁ δ δN → GradedContraction c₂ δN δP → GradedContraction (SC.Compose.composite c₁ c₂) δ δP
compose-graded {c₁ = c₁} {c₂} g₁ g₂ = record
  { ι-hom = homog-∘ {g = SpecialContraction.ι c₁} {f = SpecialContraction.ι c₂} G₁.ι-hom G₂.ι-hom
  ; π-hom = homog-∘ {g = SpecialContraction.π c₂} {f = SpecialContraction.π c₁} G₂.π-hom G₁.π-hom
  ; h-hom = λ a x sx → supp-+ (G₁.h-hom a x sx)
      (homog-∘ {g = SpecialContraction.ι c₁} {f = SpecialContraction.h c₂ ∘ₐ SpecialContraction.π c₁} G₁.ι-hom
        (homog-∘ {g = SpecialContraction.h c₂} {f = SpecialContraction.π c₁} G₂.h-hom G₁.π-hom) a x sx) }
  where
  module G₁ = GradedContraction g₁
  module G₂ = GradedContraction g₂
