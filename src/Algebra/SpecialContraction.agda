{-# OPTIONS --safe --without-K #-}
-- Special contractions of differential abelian groups (total-module form).
--
-- A special contraction of (M, dM) onto (N, dN): additive maps ι : N → M, π : M → N, h : M → M with
--   dM ι = ι dN,   π dM = dN π,   π ι = 1,   ι π = 1 − (dM h + h dM),   h ι = 0,   π h = 0,   h h = 0.
-- `refl`: the identity contraction (h = 0). `dN²`: dN dN = π dM dM ι, so dM² = 0 ⇒ dN² = 0.
-- (Composition, h = h₁ + ι₁ h₂ π₁, is the next step; not yet formalized.)
-- Same notion as `LinearSpecialContraction` in TauCeti (TauCeti/Algebra/Homology/Contraction/Linear/Basic.lean,
-- revision 46e44f31436); here stated for setoid abelian groups and proved directly.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.SpecialContraction where

open import Level using (_⊔_)
open import Algebra.Properties.AbelianGroup using (⁻¹-∙-comm)

record AddMap {a ℓa b ℓb} (M : AbelianGroup a ℓa) (N : AbelianGroup b ℓb) : Set (a ⊔ ℓa ⊔ b ⊔ ℓb) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
  field
    _⟨$⟩_ : M.Carrier → N.Carrier
    cong : ∀ {x y} → x M.≈ y → _⟨$⟩_ x N.≈ _⟨$⟩_ y
    hom : ∀ x y → _⟨$⟩_ (x M.∙ y) N.≈ (_⟨$⟩_ x N.∙ _⟨$⟩_ y)
open AddMap public using (_⟨$⟩_)

module _ {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb} where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
    open import Algebra.Properties.Group N.group using (identityˡ-unique)

  -- An additive map preserves 0 and inverses.
  hom-ε : (f : AddMap M N) → f ⟨$⟩ M.ε N.≈ N.ε
  hom-ε f = identityˡ-unique (f ⟨$⟩ M.ε) (f ⟨$⟩ M.ε) (N.sym (N.trans (AddMap.cong f (M.sym (M.identityˡ M.ε))) (AddMap.hom f M.ε M.ε)))

record SpecialContraction {a ℓa b ℓb} (M : AbelianGroup a ℓa) (N : AbelianGroup b ℓb)
    (dM : AddMap M M) (dN : AddMap N N) : Set (a ⊔ ℓa ⊔ b ⊔ ℓb) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
  field
    ι : AddMap N M
    π : AddMap M N
    h : AddMap M M
    ι-d : ∀ y → dM ⟨$⟩ (ι ⟨$⟩ y) M.≈ ι ⟨$⟩ (dN ⟨$⟩ y)
    π-d : ∀ x → π ⟨$⟩ (dM ⟨$⟩ x) N.≈ dN ⟨$⟩ (π ⟨$⟩ x)
    πι : ∀ y → π ⟨$⟩ (ι ⟨$⟩ y) N.≈ y
    ιπ : ∀ x → (ι ⟨$⟩ (π ⟨$⟩ x)) M.∙ ((dM ⟨$⟩ (h ⟨$⟩ x)) M.∙ (h ⟨$⟩ (dM ⟨$⟩ x))) M.≈ x
    hι : ∀ y → h ⟨$⟩ (ι ⟨$⟩ y) M.≈ M.ε
    πh : ∀ x → π ⟨$⟩ (h ⟨$⟩ x) N.≈ N.ε
    hh : ∀ x → h ⟨$⟩ (h ⟨$⟩ x) M.≈ M.ε

  -- dN² is the compression of dM².
  dN² : ∀ y → dN ⟨$⟩ (dN ⟨$⟩ y) N.≈ π ⟨$⟩ (dM ⟨$⟩ (dM ⟨$⟩ (ι ⟨$⟩ y)))
  dN² y = N.sym (N.trans (AddMap.cong π (AddMap.cong dM (ι-d y)))
            (N.trans (AddMap.cong π (ι-d (dN ⟨$⟩ y))) (πι (dN ⟨$⟩ (dN ⟨$⟩ y)))))

  dN²-zero : (∀ x → dM ⟨$⟩ (dM ⟨$⟩ x) M.≈ M.ε) → ∀ y → dN ⟨$⟩ (dN ⟨$⟩ y) N.≈ N.ε
  dN²-zero z y = N.trans (dN² y) (N.trans (AddMap.cong π (z _)) (hom-ε π))

module _ {a ℓa} {M : AbelianGroup a ℓa} where
  private module M = AbelianGroup M

  idMap : AddMap M M
  idMap = record { _⟨$⟩_ = λ x → x ; cong = λ e → e ; hom = λ _ _ → M.refl }

  zeroMap : AddMap M M
  zeroMap = record { _⟨$⟩_ = λ _ → M.ε ; cong = λ _ → M.refl ; hom = λ _ _ → M.sym (M.identityˡ M.ε) }

  refl : (dM : AddMap M M) → SpecialContraction M M dM dM
  refl dM = record
    { ι = idMap ; π = idMap ; h = zeroMap
    ; ι-d = λ _ → M.refl ; π-d = λ _ → M.refl ; πι = λ _ → M.refl
    ; ιπ = λ x → M.trans (M.∙-congˡ (M.trans (M.∙-congʳ (hom-ε dM)) (M.identityˡ M.ε))) (M.identityʳ x)
    ; hι = λ _ → M.refl ; πh = λ _ → hom-ε {M = M} {N = M} idMap ; hh = λ _ → M.refl }
